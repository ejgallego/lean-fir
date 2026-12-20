import Verso
import VersoManual
import VersoBlueprint
import FirBlueprint.Targets.JoinFragmentPreservation
import FirBlueprint.Targets.ArithFragmentPreservation
import FirBlueprint.Targets.ArrayFragmentPreservation
import FirBlueprint.Targets.UnifiedFragmentShowcasePreservation
import FirBlueprint.Targets.UnifiedFragmentInitialFailure
import FirBlueprint.Targets.CapturedLengthSpine
import FirBlueprint.Targets.CapturedAffineBatchWidth
import FirBlueprint.Targets.CapturedAffineHeader
import FirBlueprint.Targets.CapturedSumIndex
import FirBlueprint.Targets.CapturedRepeatedSum
import FirBlueprint.Targets.UnifiedKnownBoxParamCompiled
import FirBlueprint.Targets.UnifiedScalarFlowBatch
import FirBlueprint.Targets.UnifiedGetComparison
import FirBlueprint.Targets.UnifiedArrayMany
import FirBlueprint.Targets.CapturedAffineIterate
import FirBlueprint.Targets.CapturedForwardHead
import FirBlueprint.Targets.UnifiedCapacity
import FirBlueprint.Targets.UnifiedIncrementProductionTrace
import FirBlueprint.Targets.UnifiedArrayBoundary
import FirBlueprint.Targets.UnifiedProductTrace
import FirBlueprint.Targets.GuardWasmRuns
import FirBlueprint.Targets.BoxPressure
import FirBlueprint.Targets.UnboxCriterion
import FirBlueprint.Targets.UnboxAdmission
import FirBlueprint.Targets.UnifiedPushDomain
import FirBlueprint.Targets.UnboxBoundary
import FirBlueprint.Targets.UnifiedCachedOption
import FirBlueprint.Targets.UnifiedMixedTrace
import FirBlueprint.Targets.UnifiedReuseClosureExtension
import FirBlueprint.Targets.UnifiedUnderapplicationBody
import FirBlueprint.Targets.UnifiedUnderapplicationMatch
import FirBlueprint.Targets.UnifiedUnderapplicationFrame
import FirBlueprint.Targets.UnifiedClosureConsumption
import FirBlueprint.Targets.UnifiedUnderapplicationArguments
import FirBlueprint.Targets.UnifiedUnderapplicationDispatch
import FirBlueprint.Targets.ClosureReadiness
import FirBlueprint.Targets.ClosureTakeFrame
import FirBlueprint.Targets.ClosurePapCall
import FirBlueprint.Targets.GeneratedUnderapplicationDispatch
import FirBlueprint.Targets.CompiledPapCall
import FirBlueprint.Targets.CompiledUnderapplicationStep
import FirBlueprint.Targets.PapEntry
import FirBlueprint.Targets.CompiledPapRcReturn
import FirBlueprint.Targets.PapVoidCriterion
import FirBlueprint.Targets.RcDecRelease
import FirBlueprint.Targets.RcIncPrefix
import FirBlueprint.Targets.RcImportTrace
import FirBlueprint.Targets.ClosureEnlargedReadiness
import FirBlueprint.Targets.ClosureReuseAlignment
import FirBlueprint.Targets.ResidentLinkerRefinement
import FirBlueprint.Targets.BinaryRoundTripUnconditional
import FirBlueprint.Targets.NatFragmentWasmBytes
import FirBlueprint.Targets.ResidentArithZeroImport
import FirBlueprint.Targets.ResidentHeapObjectWasmBytes
import FirBlueprint.Targets.ResidentBignumNatAddWasmBytes
import FirBlueprint.Targets.ResidentListLayout
import FirBlueprint.Targets.ResidentSumAgreement
import FirBlueprint.Targets.ResidentArrayWasmBytes
import FirBlueprint.Targets.ResidentClosureDispatchBoundary
import FirBlueprint.Targets.ResidentReuseWasmBytesBoundary
import FirBlueprint.Targets.ResidentByteArrayWasmBytes
import FirBlueprint.Targets.ResidentArrayWasmBytesCapacityBoundary
import FirBlueprint.Targets.ResidentArrayWasmBytesBounded
import FirBlueprint.Targets.ResidentFloatWasmBytes

open Verso.Genre Verso.Genre.Manual Informal
open Verso.Genre.Manual.InlineLean

namespace FirBlueprint.Chapters.Consolidations

/-- The first heap natural cannot initialize a statically tagged local. -/
theorem taggedLiteralBoundary (program : Fir.LeanIR.ImpureProgram) (locals : Fir.Wasm.LocalKinds) :
    FirBlueprint.Contracts.UnifiedFragment.checkLet program locals .tagged (.lit (.nat (2^63 - 1))) = true ∧
    FirBlueprint.Contracts.UnifiedFragment.checkLet program locals .tagged (.lit (.nat (2^63))) = false := by
  exact ⟨rfl, rfl⟩

end FirBlueprint.Chapters.Consolidations

#doc (Manual) "Mixed-ABI preservation, resident linking and Wasm bytes" =>
%%%
tag := "compiler-consolidations"
%%%

The source checker determines which programs compile. A separate derivation
describes the execution to preserve. To run without host imports, one must
also justify the resident implementations and the transition to decoded bytes.

# Unified compilation and execution
%%%
tag := "unified-compilation"
%%%

:::definition "unified-program" (parent := "contracts") (uses := "wasm-support-check, abi-kinds-and-carriers") (lean := "FirBlueprint.Contracts.UnifiedFragment.UnifiedProgram, FirBlueprint.Contracts.UnifiedFragment.checkUnifiedProgram, FirBlueprint.Contracts.UnifiedFragment.checkUnifiedProgram_iff") (autoDeps := false)
`UnifiedProgram` requires unique declaration and export names, a code entry,
the shared Wasm support check and a check of every declaration. The last
check tracks local ABI kinds and scoped joins. It recognizes the supported
Nat and Array externals and checks the direction of representation changes.
`checkUnifiedProgram` decides this predicate.
:::

:::definition "unified-execution-budget" (parent := "contracts") (uses := "source-runtime-model, external_request_protocol") (lean := "FirBlueprint.Targets.UnifiedFragment.UnifiedExecutionBudget, FirBlueprint.Targets.UnifiedFragment.UnifiedLetExecution, FirBlueprint.Targets.UnifiedFragment.UnifiedOutcome") (autoDeps := false)
A finite derivation starts with a body, a runtime, local bindings and the
joins in scope. It records the final runtime, either a returned value or a
transfer to a join, and the total allocation charge along the selected path.
A direct call adds the callee's charge to the continuation's charge.
An increment requires room in the reference count. An unbox requires a
compatible scalar representation. These facts explain why a byte count
alone cannot witness execution.
:::

:::theorem "unified-preservation" (parent := "execution") (uses := "unified-program, unified-execution-budget, core-fragment-all-object-fields, concrete-runtime-relation, concrete-export-termination, return-post") (lean := "FirBlueprint.Targets.UnifiedFragment.unifiedCompilerPreservation") (leanDocstring := "FirBlueprint.Targets.UnifiedFragment.unifiedCompilerPreservation") (autoDeps := false)
One induction handles objects, scalar ABIs, nested joins, recursive
arithmetic, checked reference counting and dynamic Arrays. It takes successful
lowering, adaptation and host resolution. The caller supplies related
operands for the selected declaration, a returning body derivation and space
for its charge. The initial store has `unifiedProvider` installed, a clear
failure channel, related heaps with object-valued fields and agreeing closure
tables. The export returns a representation of the derived value at the
effective result ABI and relates the final store to the derived runtime.
:::

:::theorem "unified-compilation-equations" (parent := "compiler") (uses := "declaration-support-check, symbolic-module-validation") (lean := "FirBlueprint.Targets.UnifiedFragment.compilationEquations") (autoDeps := false)
For any impure program, a successful checked compilation identifies
the actual symbolic module, adapted target and resolved hosts. The
symbolic module passes validation. This result requires no fragment
membership or closure-flow analysis.
:::
:::proof "unified-compilation-equations" (uses := "symbolic-module-validation")
Inspect lowering, adaptation and resolution in order. A failed
stage contradicts success. Resolution also rules out failed
validation of the same symbolic module.
:::

:::theorem "unified-checked-acceptance" (parent := "compiler") (uses := "unified-program, symbolic-module-validation") (lean := "FirBlueprint.Targets.UnifiedFragment.unifiedCompilerAcceptance, FirBlueprint.Targets.UnifiedFragment.Examples.showcaseCompilerAcceptance") (autoDeps := false)
For a unified program, successful checked compilation supplies the
compiler outputs together with unique names, hygiene, program support
and an empty cache. The showcase instantiates this result.
:::
:::proof "unified-checked-acceptance" (uses := "unified-compilation-equations")
Read the four compiler equations from the check. Fragment membership
supplies the additional source, support and cache properties.
:::

:::theorem "unified-source-acceptance" (parent := "compiler") (uses := "unified-program, symbolic-module-validation") (lean := "FirBlueprint.Targets.UnifiedFragment.unifiedCompilerAcceptance_sourceOnly") (autoDeps := false)
For every admitted unified program, `lowerSupported` succeeds, the symbolic
module validates, `FirTalos.adapt` succeeds and the hosts resolve. The proof
also establishes that the compiler's cache table is empty.
:::

:::theorem "unified-end-to-end" (parent := "execution") (uses := "unified-program, unified-execution-budget, symbolic-module-validation, core-fragment-all-object-fields, concrete-runtime-relation, concrete-export-termination, return-post") (lean := "FirBlueprint.Targets.UnifiedFragment.unifiedEndToEndPreservation") (leanDocstring := "FirBlueprint.Targets.UnifiedFragment.unifiedEndToEndPreservation") (autoDeps := false)
For an admitted program and a returning body derivation under the invocation
conditions above, there exist actual compiler outputs satisfying all four
pipeline equations. Calling the adapted export with the physical arguments
in stack order produces the related result and runtime at the selected ABI.
:::

:::proof "unified-end-to-end" (uses := "unified-source-acceptance, unified-preservation")
Construct the symbolic module, its adaptation and the resolved hosts from
source admission. Use those same outputs in execution preservation, reversing
the operands to pass from stack order to declaration order.
:::

:::theorem "unified-array-extension" (parent := "execution") (uses := "concrete-export-termination, return-post") (lean := "FirBlueprint.Targets.UnifiedFragment.ArrayExtension.capturedAffineNat_unifiedEndToEnd, FirBlueprint.Targets.UnifiedFragment.ArrayExtension.capturedRecursiveLength_unifiedEndToEnd, FirBlueprint.Targets.UnifiedFragment.ArrayExtension.capturedListSum_unifiedEndToEnd, FirBlueprint.Targets.UnifiedFragment.ArrayExtension.buildPushTwoSize_unifiedEndToEnd, FirBlueprint.Targets.UnifiedFragment.ArrayExtension.pushAndReadBack_unifiedEndToEnd") (autoDeps := false)
The Array operations are `Array.emptyWithCapacity`, `Array.push`, `Array.size`
and `Array.get!Internal` with erased type-argument slots. The unified theorem
applies to the captured `capturedAffineNat`, `List.length` and `List.sum`,
and to `buildPushTwoSize` and `pushAndReadBack`. The
{bpref "unified-mixed-word"}[word round trip] combines these Array operations
with scalar values and ownership checks.
:::

:::proof "unified-array-extension" (uses := "unified-end-to-end")
Translate the existing charged derivations for recursive lists and Arrays
into the unified judgment. Apply preservation to the supplied inputs.
:::

:::theorem "unified-showcase" (parent := "execution") (tags := "program-instance, retire-after-return") (lean := "FirBlueprint.Targets.UnifiedFragment.Examples.factorialUnifiedPreservation, FirBlueprint.Targets.UnifiedFragment.Examples.factorialUnified_5, FirBlueprint.Targets.UnifiedFragment.Examples.crossFeatureShowcaseUnifiedPreservation, FirBlueprint.Targets.UnifiedFragment.Examples.crossFeatureShowcaseUnified_word") (autoDeps := false)
Factorial returns the represented mathematical result whenever its recursive
allocation budget fits. The {bpref "unified-factorial-range"}[exact initial range] ends at
70,201. For input five the export returns tagged 120, or `i32 241`.
A second export boxes a UInt64, manipulates a constructor, transfers through a
join and runs the recursive computation at five. For every UInt64 input it
returns the identical i64 word, including `0xfedcba9876543210`. The
{bpref "unified-showcase-range"}[two-input theorem] varies both arguments.
:::

:::proof "unified-showcase" (uses := "unified-preservation, unified-checked-acceptance")
Instantiate the compiler equations for the showcase. Its charged source runs
give both the final runtime and the exact physical result for the chosen input.
:::

:::theorem "unified-box-roundtrip" (parent := "execution") (tags := "program-instance, retire-after-return") (lean := "FirBlueprint.Targets.UnifiedFragment.Examples.uint64BoxRoundTripUnifiedPreservation") (autoDeps := false)
The standalone boxing export also preserves every UInt64 input under the unified
argument and result relations.
:::

:::proof "unified-box-roundtrip" (uses := "scalar-preservation")
Identify the checked outputs of the standalone scalar compiler, then specialize
its preservation theorem with the exact box allocation and matching unbox.
:::

:::theorem "unified-tagged-bound" (parent := "compiler") (lean := "FirBlueprint.Chapters.Consolidations.taggedLiteralBoundary, FirBlueprint.Contracts.UnifiedFragment.checkLet") (autoDeps := false)
The tagged literal check accepts $`2^{63}-1` and rejects $`2^{63}`.
The latter natural needs a heap-capable representation. The broader `tobj`
literal rule admits both values.
:::

:::theorem "unified-entry-limits" (parent := "execution") (uses := "return-post") (lean := "FirBlueprint.Targets.UnifiedFragment.Examples.factorialExceedsWasm32, FirBlueprint.Targets.UnifiedFragment.InitialFailure.identityCounterexample") (autoDeps := false)
For sufficiently large inputs even the last multiplication in factorial exceeds
the entire Wasm32 address space. A separate UInt64 identity needs zero bytes
and still violates the clear-failure return postcondition if a failure is already
pending at entry. These witnesses explain the budget and `start.host.failure? = none`
premises of the execution theorem.
:::

## From a body derivation to a named call

:::theorem "fragment-interpreter-witnesses" (parent := "execution") (uses := "named-source-entry, executable_evaluation") (lean := "FirBlueprint.Targets.JoinFragment.JoinExecutionBudget.entryEvaluates, FirBlueprint.Targets.ArrayFragment.ArrayExecutionBudget.entryEvaluates, FirBlueprint.Targets.ArithFragment.ArithExecutionBudget.entryEvaluates") (autoDeps := false)
The Join, Array and arithmetic fragments each have a theorem taking a
returning derivation for that fragment to a named interpreter evaluation.
Each uses the declaration and its parameter binding. The Join proof uses
source admission to control the scope of jumps. The Array proof also bounds
the charge below `2^32`.
:::

:::definition "unified-capacity-guard" (parent := "contracts") (uses := "executable_evaluation, named-source-entry") (lean := "FirBlueprint.Targets.UnifiedFragment.CapacitiesFit, FirBlueprint.Targets.UnifiedFragment.CanReplay") (autoDeps := false)
The validation handler accepts an Array capacity below $`2^{32}`. The
local condition checks this at each reachable creation request. For
replay it also suffices to bound the total charge below $`2^{32}`,
since a creation charges at least one byte per slot.
:::

:::theorem "unified-capacity-necessity" (parent := "execution") (uses := "unified-capacity-guard, source-fuel-runner") (lean := "FirBlueprint.Targets.UnifiedFragment.CapacitiesFit.after, FirBlueprint.Targets.UnifiedFragment.CapacitiesFit.advance, FirBlueprint.Targets.UnifiedFragment.CapacitiesFit.of_return") (autoDeps := false)
The local condition holds along the whole execution of any source
call that returns successfully, regardless of the total charge.
:::
:::proof "unified-capacity-necessity" (uses := "run_done_soundness")
An oversized request would finish the same deterministic execution
with a fault. A terminal return rules this out. Reachability from any
later state implies reachability from the initial state.
:::

:::theorem "unified-let-replay" (parent := "execution") (uses := "unified-capacity-guard, unified-program, unified-execution-budget, executable_evaluation, source-charged-steps, unified-invocation-safety") (lean := "FirBlueprint.Targets.UnifiedFragment.UnifiedLetExecution.chargedStepsUnder, FirBlueprint.Targets.ArrayFragment.ArrayExternalBudget.sourceCallIf, FirBlueprint.Targets.UnifiedFragment.UnifiedLetExecution.chargedSteps, FirBlueprint.Targets.UnifiedFragment.UnifiedLetExecution.steps") (autoDeps := false)
Under either replay condition a charged primitive binding takes a nonempty
executable path to the continuation with the derived runtime and binding.
The path carries that same charge under the local policy and preserves
the pending frames. Imports use the validation implementation.
:::
:::proof "unified-let-replay"
A local operation advances once. For an import, stage the named call, use
the declaration signature to bind the arguments, then resume the caller
with the response. The trace records the same request and response.
:::

:::theorem "unified-body-replay" (parent := "execution") (uses := "unified-capacity-guard, unified-program, unified-execution-budget, executable_evaluation, source-charged-steps, unified-invocation-safety") (lean := "FirBlueprint.Targets.UnifiedFragment.UnifiedExecutionBudget.chargedYieldsUnder, FirBlueprint.Targets.UnifiedFragment.UnifiedExecutionBudget.chargedYields, FirBlueprint.Targets.UnifiedFragment.UnifiedExecutionBudget.yields, FirBlueprint.Targets.UnifiedFragment.UnifiedExecutionBudget.evaluates") (autoDeps := false)
A returning derivation of an admitted declaration body satisfying either
condition reaches a yielded value in the exact final runtime. The local
charges sum to the derived cost, including calls inside the body. With no
pending frames the next inspection reports the returned observation.
:::
:::proof "unified-body-replay" (uses := "unified-let-replay")
Induct on the derivation. Calls save the caller's bindings and joins on
a frame and run the callee with empty joins. A jump leaves the interpreter's
join list intact. Freshness of binder names ensures that looking up any
lexically visible label still selects its original destination.
:::

:::theorem "unified-entry-replay" (parent := "execution") (uses := "unified-capacity-guard, unified-program, unified-execution-budget, named-source-entry, executable_evaluation, source-charged-steps, unified-invocation-safety") (lean := "FirBlueprint.Targets.UnifiedFragment.UnifiedExecutionBudget.entryChargedUnder, FirBlueprint.Targets.UnifiedFragment.UnifiedExecutionBudget.entryCharged, FirBlueprint.Targets.UnifiedFragment.UnifiedExecutionBudget.entryEvaluates") (autoDeps := false)
Under either condition a named call has the same observation when its
positive number of parameters binds exactly to the supplied arguments.
:::
:::proof "unified-entry-replay" (uses := "unified-body-replay")
Positive arity bypasses the global cache. Exact saturation enters the
body with no pending application, so prepend this step to the body path.
:::

:::theorem "unified-named-execution" (parent := "execution") (uses := "unified-program, unified-execution-budget, source-fuel-runner, symbolic-module-validation, core-fragment-all-object-fields, concrete-runtime-relation, concrete-export-termination, return-post") (lean := "FirBlueprint.Targets.UnifiedFragment.unifiedNamedExecution") (autoDeps := false)
Fix a positive-arity entry and its parameter and result kinds. One validated
compilation works for every related invocation with a returning derivation
and room for its charge. For all sufficiently large fuel bounds `runProgram`
returns the derived observation. The adapted export terminates with the
corresponding value and runtime.
:::
:::proof "unified-named-execution" (uses := "unified-source-acceptance, unified-entry-replay, source-run-completeness, unified-preservation")
Choose the compiler outputs before introducing the arguments. The positive
heap cursor leaves strictly less than $`2^{32}` bytes for allocations.
Apply named replay and fuel completeness to the same derivation used in
export preservation.
:::

:::theorem "unified-mixed-word" (parent := "execution") (uses := "source-fuel-runner, concrete-export-termination, return-post") (tags := "program-instance, retire-after-return") (lean := "FirBlueprint.Targets.UnifiedFragment.ArrayExtension.mixedArrayScalarJoinRC_allInputs, FirBlueprint.Targets.UnifiedFragment.ArrayExtension.mixedArrayScalarJoinRC_unifiedEndToEnd") (autoDeps := false)
For every `UInt64` input the mixed Array program returns that word in
both the named interpreter and a single compiled export. This includes
`0xfedcba9876543210`. The two results refer to the same source runtime.
:::
:::proof "unified-mixed-word" (uses := "unified-named-execution")
Box the input and push it after a zero. The first push's size, plus zero,
selects the second element. Retain and release the fetched box, put it
in a constructor, project the field and unbox it. The join returns the
original word. The allocation charge and reference counts are independent
of the word's bits.
:::

## From a successful named call to the export

:::definition "unified-invocation-safety" (parent := "contracts") (uses := "source-prefix-safety, named-source-entry, source-runtime-model") (lean := "FirBlueprint.Targets.UnifiedFragment.SafeInvocation, FirBlueprint.Targets.UnifiedFragment.LocalCharge, FirBlueprint.Targets.UnifiedFragment.LetCharge, FirBlueprint.Targets.UnifiedFragment.DirectCharge, FirBlueprint.Targets.UnifiedFragment.ExternalInputs") (autoDeps := false)
Check each successful advance of the validation interpreter against the
remaining allocation reserve. Charge a primitive at its binding. A call to
a code body pays for the operations reached inside it.

* Require the appropriate scalar representation at unbox and space in a
  32-bit reference count at increment.
* Give the natural inputs for arithmetic and the live Array receiver for
  size, push and read. Push needs a nonpersistent receiver with one owner
  and a spare slot. A read needs an object at the selected index or fallback,
  with room to retain it. Creation charges the requested capacity.

These checks concern the current source state. They assume no successful
result, body derivation or target execution. An
{bpref "source-invariant-safety"}[inductive invariant] can justify them
uniformly in fuel.
:::

:::theorem "unified-primitive-recovery" (parent := "execution") (uses := "unified-invocation-safety, unified-program, unified-execution-budget") (lean := "FirBlueprint.Targets.UnifiedFragment.DirectCharge.derive, FirBlueprint.Targets.UnifiedFragment.ExternalInputs.derive") (autoDeps := false)
A checked local binding with a successful evaluation and its local charge
yields a primitive derivation. For an external binding, the lookup and
argument equations and the input conditions suffice to construct the
response and its charged derivation.
:::
:::proof "unified-primitive-recovery"
Invert evaluation of each direct binding. For a push, the live cell
lookup justifies the heap update. For a read, the selected object's
representation and reference count justify the retain.
:::

:::definition "unified-run-guards" (parent := "contracts") (uses := "unified-program, source-runtime-model, executable_evaluation") (lean := "FirBlueprint.Targets.UnifiedFragment.ArrayRoom, FirBlueprint.Targets.UnifiedFragment.LetGuard, FirBlueprint.Targets.UnifiedFragment.StepGuard, FirBlueprint.Targets.UnifiedFragment.GuardsHold") (autoDeps := false)
Consider every reachable source step that advances. Four checks
concern the state just before the operation.

* Unbox requires compatibility with the declared scalar kind.
* An explicit increment must fit the 32-bit reference count.
* A pushed Array must be ordinary and uniquely owned, with a spare slot.
* When an Array read selects a heap reference, its count must allow
  one more owner. This also applies to the fallback.

These guards mention neither allocation charges nor an assumed return.
:::

:::theorem "unified-returned-inputs" (parent := "execution") (uses := "unified-run-guards, unified-invocation-safety, unified-program-meter") (lean := "FirBlueprint.Targets.UnifiedFragment.ExternalInputs.room, FirBlueprint.Targets.UnifiedFragment.Recovery.externalInputs_of_call, FirBlueprint.Targets.UnifiedFragment.externalCharge_of_call_iff") (autoDeps := false)
For a supported external call that returns, the meter can assign a
charge exactly when the two Array resource checks hold. Arithmetic
and comparison require no additional operand hypotheses.
:::
:::proof "unified-returned-inputs" (uses := "unified-meter-exact")
Invert the actual handler. Successful decoding gives both natural
arguments, or the capacity, live Array receiver and index appropriate
to the operation. Successful retain forces an object and liveness.
Use the remaining resource checks to complete the input relation.
Conversely the input relation implies both checks.
:::

:::theorem "unified-guard-recovery" (parent := "execution") (uses := "unified-run-guards, unified-program, unified-execution-budget, source-fuel-runner") (lean := "FirBlueprint.Targets.UnifiedFragment.unifiedExecution_of_guards") (autoDeps := false)
For a saturated positive-arity admitted entry, a raw return and the
four guards suffice to recover a charged body derivation and the
full runtime behind the observation. No reserve is supplied.
:::
:::proof "unified-guard-recovery" (uses := "unified-returned-inputs, unified-primitive-recovery, unified-let-replay, unified-capacity-necessity")
Induct on available fuel. Temporarily defer the existence of a
charge where only the guards are known. At a direct let, successful
evaluation and the unbox guard determine the charge. At an external
let, saturation forces the handler to run next. A fault would preclude
the observed return, so its successful call supplies the missing
operands. Each recovered step has an actual charge.
:::

:::theorem "unified-interpreter-bridge" (parent := "execution") (uses := "unified-program, unified-execution-budget, unified-invocation-safety, source-fuel-runner") (lean := "FirBlueprint.Targets.UnifiedFragment.unifiedExecution_of_runProgram") (autoDeps := false)
Suppose an exactly saturated, positive-arity named call to the admitted
entry reports a returned value. If its prefix is safe with reserve
$`b`, there is a returning body derivation with charge at most
$`b` and the same observation. This recovers the value, heap, world and
ordered trace. The internal allocation cursor is existential.
:::
:::proof "unified-interpreter-bridge" (uses := "unified-returned-inputs, unified-primitive-recovery, unified-let-replay, unified-capacity-necessity")
Induct on fuel, retaining the unconsumed suffix of the successful run.
The suffix supplies the local capacity condition. For a primitive,
replay its derived steps to identify the continuation in that suffix.
For a code call, recover the callee up to its yield and
resume the saved caller frame. A jump stops the current derivation at its
lexical destination. Only the matching join continues in its body. The
remaining reserve bounds the next derivation in both cases.
:::

:::theorem "unified-run-preservation" (parent := "execution") (uses := "unified-program, unified-invocation-safety, source-fuel-runner, symbolic-module-validation, core-fragment-all-object-fields, concrete-runtime-relation, concrete-export-termination, return-post") (lean := "FirBlueprint.Targets.UnifiedFragment.unifiedRunPreservation") (autoDeps := false)
One validated compilation preserves all safe, successful named calls
at the fixed positive-arity entry and result ABI. The arguments bind exactly
and are related to the physical arguments in stack order. The initial store
satisfies the runtime, object-field, table, provider, failure-channel and
reserve conditions. The adapted export terminates with the represented value
and a store related to a runtime realizing the observed heap, world and trace.
:::
:::proof "unified-run-preservation" (uses := "unified-interpreter-bridge, unified-named-execution")
Recover the derivation from the run, restrict the available space to its
actual charge, and specialize the compiled export guarantee.
:::

## Computing the required reserve

:::definition "unified-program-meter" (parent := "contracts") (uses := "source-meter, named-source-entry") (lean := "FirBlueprint.Targets.UnifiedFragment.measuredProgram, FirBlueprint.Targets.UnifiedFragment.localCharge?, FirBlueprint.Targets.UnifiedFragment.letCharge?, FirBlueprint.Targets.UnifiedFragment.directCharge?, FirBlueprint.Targets.UnifiedFragment.externalCharge?, FirBlueprint.Targets.UnifiedFragment.incrementFits") (autoDeps := false)
The unified meter uses the current environment and runtime to compute
the local charge. It checks the unbox representation, the arithmetic
and Array operands, and the headroom for a reference-count increment.
The interpreter still decides whether each inspection advances.
:::

:::theorem "unified-meter-exact" (parent := "execution") (uses := "unified-program-meter, unified-invocation-safety") (lean := "FirBlueprint.Targets.UnifiedFragment.directCharge?_iff, FirBlueprint.Targets.UnifiedFragment.externalCharge?_iff, FirBlueprint.Targets.UnifiedFragment.incrementFits_iff, FirBlueprint.Targets.UnifiedFragment.localCharge?_exact, FirBlueprint.Targets.UnifiedFragment.measuredProgram_iff") (autoDeps := false)
Metering succeeds with result $`r` and charge at most $`b` exactly when
the validation run gives $`r` and the invocation is safe at reserve $`b`.
There is no admission, termination or compilation premise.
:::
:::proof "unified-meter-exact" (uses := "source-meter-safety")
Compare each local test with its input predicate. For a call that advances,
the argument evaluation has succeeded, so the external check applies to
exactly those arguments. Use exactness for every step in the prefix.
:::

:::theorem "unified-meter-replay" (parent := "execution") (uses := "unified-capacity-guard, unified-program, unified-execution-budget, unified-program-meter") (lean := "FirBlueprint.Targets.UnifiedFragment.UnifiedExecutionBudget.measuredUnder, FirBlueprint.Targets.UnifiedFragment.UnifiedExecutionBudget.measured, FirBlueprint.Targets.UnifiedFragment.UnifiedExecutionBudget.uniqueResult") (autoDeps := false)
If one returning derivation of an admitted declaration body satisfies
either replay condition, every returning derivation agrees with it on
the result, charge and entire final runtime.
For a saturated positive-arity entry with such a derivation there is a
sharp fuel threshold. Every shorter run exhausts at a charge no greater
than the derived one. Every run at or above the threshold
reports the derived observation and charge.
:::
:::proof "unified-meter-replay" (uses := "unified-capacity-necessity, unified-entry-replay, unified-body-replay, unified-meter-exact, source-meter-resume")
The charged path determines the exact total. Compare the terminal states
of two body paths to recover even the allocation cursor and global cache.
Meter both at a common sufficient fuel bound to identify their charges.
:::

:::theorem "unified-meter-at-fuel" (parent := "execution") (uses := "unified-program, unified-execution-budget, unified-program-meter, source-fuel-runner") (lean := "FirBlueprint.Targets.UnifiedFragment.unifiedMeasured_atFuel_iff") (autoDeps := false)
Fix an admitted positive-arity entry, exactly bound arguments, a returned
observation, a fuel bound and a byte count. The meter reports that
observation and count exactly when the raw interpreter returns the
observation at that same fuel and a body derivation realizes both.
There is no upper bound on the byte count.
:::
:::proof "unified-meter-at-fuel" (uses := "unified-meter-exact, unified-interpreter-bridge, unified-entry-replay, unified-capacity-necessity, source-meter-resume")
Recover a derivation using the measured charge as the reserve. Since the
original run finished, the recovered path fits in the same fuel. Replaying
at that bound identifies the recovered charge with the measured one.
:::

:::theorem "unified-guards-exact" (parent := "execution") (uses := "unified-run-guards, unified-program, unified-program-meter, source-fuel-runner") (lean := "FirBlueprint.Targets.UnifiedFragment.LocalCharge.guard, FirBlueprint.Targets.UnifiedFragment.GuardsHold.of_measured, FirBlueprint.Targets.UnifiedFragment.guards_iff_measured, FirBlueprint.Targets.UnifiedFragment.rejected_iff") (autoDeps := false)
On the same successful call, the four guards are necessary and
sufficient for the meter to succeed at some charge. If the meter
rejects the return, there is a reachable advancing step where a
guard fails. No larger reserve can repair that failure.
:::
:::proof "unified-guards-exact" (uses := "unified-guard-recovery, unified-meter-at-fuel, unified-meter-exact")
Replay the recovered path at the given fuel. For necessity, follow
any reachable prefix of the measured return to its next advance.
The local charge there implies the guard. Determinism precludes
a different outcome at that fuel.
:::

:::theorem "unified-guarded-preservation" (parent := "execution") (uses := "unified-run-guards, unified-program, unified-program-meter, unified-invocation-safety, source-fuel-runner, concrete-runtime-relation, concrete-export-termination, return-post") (lean := "FirBlueprint.Targets.UnifiedFragment.unifiedGuardedPreservation") (autoDeps := false)
Compile once before the invocation. A guarded source return fixes a
final runtime and the least sufficient reserve. For every related
initial store with that much space and represented arguments, the
export terminates with the full return relation.
:::
:::proof "unified-guarded-preservation" (uses := "unified-guard-recovery, unified-meter-at-fuel, source-meter-safety, unified-named-execution")
Obtain the charge from the raw run, use meter determinism to show
minimality, then specialize the compiled simulation to the supplied
store and that charge.
:::

:::theorem "unified-safety-converse" (parent := "execution") (uses := "unified-program, unified-execution-budget, unified-invocation-safety, source-fuel-runner") (lean := "FirBlueprint.Targets.UnifiedFragment.safeInvocation_iff_of_return") (autoDeps := false)
On such a successful call, the independent safety condition is
equivalent to existence of a returning derivation with the same
observation and charge at most the chosen reserve.
:::
:::proof "unified-safety-converse" (uses := "unified-interpreter-bridge, unified-meter-at-fuel, unified-meter-exact")
Recover the derivation from safety. In the converse direction,
meter the given derivation at the original fuel and compare its
charge to the reserve.
:::

:::theorem "unified-meter-converse" (parent := "execution") (uses := "unified-program, unified-execution-budget, unified-program-meter, unified-capacity-guard") (lean := "FirBlueprint.Targets.UnifiedFragment.unifiedMeasured_iff_capacities, FirBlueprint.Targets.UnifiedFragment.unifiedMeasured_iff") (autoDeps := false)
Some fuel bound reports the returned observation and count under the
meter if and only if a returning derivation realizes both and each
reachable creation capacity fits. For byte counts below $`2^{32}`,
the derivation alone suffices.
:::
:::proof "unified-meter-converse" (uses := "unified-meter-at-fuel, unified-capacity-necessity, unified-meter-replay")
A successful run gives the capacity condition. In the converse direction
choose one inspection beyond the path length.
:::

:::theorem "unified-measured-preservation" (parent := "execution") (uses := "unified-program, unified-program-meter, symbolic-module-validation, concrete-runtime-relation, concrete-export-termination, return-post") (lean := "FirBlueprint.Targets.UnifiedFragment.unifiedMeasuredPreservation") (autoDeps := false)
A single metered return supplies the source run and safety evidence for
the compiled export. One compilation covers every such saturated invocation
of the admitted positive-arity entry with related arguments and an
admissible starting store that has room for the measured charge.
:::
:::proof "unified-measured-preservation" (uses := "unified-meter-exact, unified-run-preservation")
Use the computed charge itself as the reserve in the named-call theorem.
:::

## What changes at a nullary entry

The positive-arity hypothesis in the {bpref "unified-run-preservation"}[named-call
theorem] excludes a real difference between the two entry protocols. On
a cache miss the named call publishes its result after the body yields.
The target runs the body directly.

:::theorem "unified-cache-hit" (parent := "execution") (uses := "nullary_cache_semantics, unified-program-meter, named-source-entry") (lean := "FirBlueprint.Targets.UnifiedFragment.Nullary.hit_iff, FirBlueprint.Targets.UnifiedFragment.Nullary.published") (autoDeps := false)
A call with no arguments that finds a cached result returns it at
every fuel bound of at least two. The charge is zero. The lookup
precedes declaration selection, so this needs no program admission.
:::
:::proof "unified-cache-hit" (uses := "source-run-fuel-threshold, unified-meter-exact")
The first inspection yields the cached value and the second reports
the observation. The runtime, including its trace, stays unchanged.
:::

:::theorem "unified-cache-miss" (parent := "execution") (uses := "nullary_cache_semantics, unified-program, unified-execution-budget, unified-capacity-guard, unified-program-meter, source-charged-steps") (lean := "FirBlueprint.Targets.UnifiedFragment.Nullary.missSteps, FirBlueprint.Targets.UnifiedFragment.Nullary.repeat_iff") (autoDeps := false)
On a miss at an admitted nullary entry, suppose a returning body
derivation satisfies either replay condition. If the body advances
$`n` times, the first call needs $`n+3` fuel and charges exactly the
body cost. Repeating the call with the published runtime needs two
units and returns the same observation at zero charge.
:::
:::proof "unified-cache-miss" (uses := "unified-body-replay, unified-cache-hit, source-run-fuel-threshold, unified-meter-exact")
Run the body under one pending cache frame. Entry and publication
each advance once, then the final inspection reports the value.
Publication first marks the result persistent and then records it
under the entry name.
:::

:::theorem "unified-cache-recovery" (parent := "execution") (uses := "nullary_cache_semantics, unified-program, unified-execution-budget, unified-invocation-safety, unified-program-meter, source-fuel-runner") (lean := "FirBlueprint.Targets.UnifiedFragment.Nullary.recoverMiss, FirBlueprint.Targets.UnifiedFragment.Nullary.miss_iff") (autoDeps := false)
On a cold successful call, safety recovers the body derivation before
publication. A measured return at given fuel and cost is equivalent to
a raw return at that fuel and a body derivation at that cost whose
published result realizes the observation.
:::
:::proof "unified-cache-recovery" (uses := "unified-primitive-recovery, unified-capacity-necessity, unified-cache-miss, unified-meter-exact")
Recover the body with the cache frame still on the stack. A successful
return must consume this frame before the terminal inspection.
Meter the recovered path at the original fuel to identify its cost.
:::

:::theorem "unified-cache-guards" (parent := "execution") (uses := "unified-run-guards, nullary_cache_semantics, unified-program-meter, source-fuel-runner") (lean := "FirBlueprint.Targets.UnifiedFragment.Nullary.miss_guards_iff, FirBlueprint.Targets.UnifiedFragment.Nullary.hit_guards") (autoDeps := false)
A returning cold call to a nullary admitted entry passes the meter
exactly when the four guards hold. A hit satisfies the guards
without inspecting the declaration.
:::
:::proof "unified-cache-guards" (uses := "unified-cache-recovery, unified-cache-hit, unified-guard-recovery, unified-guards-exact")
Recover the body under its publication frame and replay the
publication. A cache hit needs only the zero-cost entry step.
:::

:::theorem "unified-cache-observation" (parent := "execution") (uses := "nullary_cache_semantics, source-runtime-model") (lean := "FirBlueprint.Targets.UnifiedFragment.Nullary.observation_iff, FirBlueprint.Targets.UnifiedFragment.Nullary.observation_changes_iff") (autoDeps := false)
Publication changes the returned observation exactly when the result
points to a live heap cell that is not yet persistent. The observation
omits the new global binding but includes the heap.
:::
:::proof "unified-cache-observation"
Marking the root removes one live ordinary cell from the heap's count.
Recursing through its owned fields can only decrease that count further.
This argument also covers cycles and sharing.
:::

:::theorem "unified-cache-frame" (parent := "execution") (uses := "unified-execution-budget, nullary_cache_semantics, return-post, concrete-runtime-relation") (lean := "FirBlueprint.Targets.UnifiedFragment.UnifiedLetExecution.globals, FirBlueprint.Targets.UnifiedFragment.UnifiedExecutionBudget.globals, FirBlueprint.Targets.UnifiedFragment.UnifiedExecutionBudget.excludesPublication") (autoDeps := false)
Every unified body derivation preserves the global table. After a
miss, no concrete store satisfying the body's return postcondition
can refine the published runtime, even with a different witness.
:::
:::proof "unified-cache-frame"
Induct through calls and joins. Neither the primitive operations nor
recursive releases change globals. A concrete slot initialized for the
published entry would force the same entry in the body's global table,
contradicting the miss.
:::

:::theorem "unified-cold-export" (parent := "execution") (uses := "unified-program, unified-program-meter, named-source-entry, nullary_cache_semantics, concrete-runtime-relation, concrete-export-termination, return-post") (lean := "FirBlueprint.Targets.UnifiedFragment.Nullary.coldExport") (autoDeps := false)
For each admitted nullary code entry, one compilation works for every
cold measured return with a related initial store and enough space.
The named machine reaches the published runtime. The export satisfies
the postcondition for the body runtime. The same export cannot satisfy
the postcondition for the published runtime.
:::
:::proof "unified-cold-export" (uses := "unified-cache-recovery, unified-cache-miss, unified-cache-frame, unified-source-acceptance, unified-preservation")
Use the recovered derivation for both source replay and body
preservation. If both target postconditions held, run the same export
at a fuel bound large enough for both. Its deterministic result would
contradict the global-table argument.
:::

:::theorem "unified-cached-option" (parent := "execution") (uses := "nullary_cache_semantics, unified-program-meter, source-runtime-model, concrete-export-termination, return-post") (lean := "FirBlueprint.Targets.UnifiedFragment.CachedOption.admitted, FirBlueprint.Targets.UnifiedFragment.CachedOption.kind, FirBlueprint.Targets.UnifiedFragment.CachedOption.derivation, FirBlueprint.Targets.UnifiedFragment.CachedOption.publish, FirBlueprint.Targets.UnifiedFragment.CachedOption.changed, FirBlueprint.Targets.UnifiedFragment.CachedOption.first_iff, FirBlueprint.Targets.UnifiedFragment.CachedOption.next_iff, FirBlueprint.Targets.UnifiedFragment.CachedOption.compiled") (autoDeps := false)
For every UInt64 literal, a nullary function boxes the word and
returns it inside an Option. The first call needs seven units of fuel
and 80 bytes. Publication makes both cells persistent with zero
reference counts, changing the observation. The next call needs two
units of fuel and no allocation. The compiled export realizes the two
ordinary objects and cannot realize the published runtime.
:::
:::proof "unified-cached-option" (uses := "unified-cache-hit, unified-cache-miss, unified-cache-observation, unified-cold-export, unified-meter-replay")
Compute the six advances before the first terminal inspection.
The box and the constructor each cost 40 bytes. The general
incompatibility theorem applies to this admitted body, and uniqueness
identifies the exact state before publication.
:::

## Exact costs for the mixed word and Array programs

:::theorem "unified-mixed-trace" (parent := "execution") (uses := "unified-mixed-word, source-fuel-runner, unified-execution-budget, unified-program-meter, unified-invocation-safety") (lean := "FirBlueprint.Targets.UnifiedFragment.ArrayExtension.mixedFinal, FirBlueprint.Targets.UnifiedFragment.ArrayExtension.mixedTrace, FirBlueprint.Targets.UnifiedFragment.ArrayExtension.mixedRun_iff, FirBlueprint.Targets.UnifiedFragment.ArrayExtension.mixedExact, FirBlueprint.Targets.UnifiedFragment.ArrayExtension.mixedMeasured_iff, FirBlueprint.Targets.UnifiedFragment.ArrayExtension.mixedReserve_iff") (autoDeps := false)
For every `UInt64`, the 30th advance has yielded the input word. Reporting
the result requires 31 fuel. The heap contains the box at location zero
with two owners, the two-element Array at one and the constructor at two.
The trace specifies all six requests and responses. For every completing
fuel bound the least reserve is 144 bytes, split as 40 for the box, 64
for the Array and 40 for the constructor.
:::
:::proof "unified-mixed-trace" (uses := "source-run-fuel-threshold, unified-body-replay, unified-entry-replay, unified-meter-exact, source-meter-resume")
Reduce the 30-step run with the word left symbolic. Compare the terminal
state with charged replay, then use exact metering at every completing bound.
:::

:::theorem "unified-mixed-export" (parent := "execution") (uses := "unified-mixed-trace, concrete-export-termination, return-post") (tags := "program-instance, retire-after-return") (lean := "FirBlueprint.Targets.UnifiedFragment.ArrayExtension.mixedExport") (autoDeps := false)
One compiled export realizes the specified final runtime and returns
the original word for all $`2^{64}` inputs.
:::
:::proof "unified-mixed-export" (uses := "unified-named-execution")
Use the exact derivation with the empty initial store and a 144-byte reserve.
:::

:::theorem "unified-capacity-export" (parent := "execution") (uses := "unified-program, unified-execution-budget, concrete-runtime-relation, concrete-export-termination, return-post") (tags := "program-instance, retire-after-return") (lean := "FirBlueprint.Targets.UnifiedFragment.Capacity.admitted, FirBlueprint.Targets.UnifiedFragment.Capacity.onePush, FirBlueprint.Targets.UnifiedFragment.Capacity.budget_iff, FirBlueprint.Targets.UnifiedFragment.Capacity.onePushAllCapacities") (autoDeps := false)
One compiled entry creates an Array of the supplied capacity, pushes
that input and returns size one. The proof covers every capacity from
1 through 536,870,780. In the initial heap the address constraint is
$`1024 + 32 + 8c \le 2^{32}` for capacity $`c`.
:::
:::proof "unified-capacity-export" (uses := "unified-named-execution")
The empty Array has one owner and a spare slot. Charge its header and
slots at creation. Both push and size have zero allocation cost.
:::

:::theorem "unified-capacity-boundary" (parent := "execution") (uses := "unified-capacity-export, unified-invocation-safety, unified-program-meter, source-fuel-runner") (lean := "FirBlueprint.Targets.UnifiedFragment.Capacity.zeroReturns, FirBlueprint.Targets.UnifiedFragment.Capacity.zeroRejected, FirBlueprint.Targets.UnifiedFragment.Capacity.zeroUnsafe, FirBlueprint.Targets.UnifiedFragment.Capacity.zeroNoDerivation, FirBlueprint.Targets.UnifiedFragment.Capacity.positiveRun, FirBlueprint.Targets.UnifiedFragment.Capacity.capacityBoundary") (autoDeps := false)
From zero through 4,294,967,295 slots the validation interpreter returns
one at every fuel bound of at least 12. Safety at such a bound is
equivalent to positive capacity and room for the Array. At zero, even
unlimited reserve cannot satisfy the in-place rule. There is no returning
unified derivation at any charge.
:::
:::proof "unified-capacity-boundary" (uses := "unified-capacity-necessity, unified-entry-replay, unified-meter-exact, source-meter-resume")
At zero the source invalidates the first cell and allocates a fresh
two-slot Array. The meter rejects the push on the fifth advance. Any
derivation would replay at 12 fuel and contradict that rejection. At positive capacities replay gives the exact charge.
:::

:::theorem "unified-capacity-meter" (parent := "execution") (uses := "unified-capacity-export, unified-program-meter, unified-capacity-guard") (lean := "FirBlueprint.Targets.UnifiedFragment.Capacity.oversized, FirBlueprint.Targets.UnifiedFragment.Capacity.capacityFit_iff, FirBlueprint.Targets.UnifiedFragment.Capacity.measured_iff, FirBlueprint.Targets.UnifiedFragment.Capacity.largest") (autoDeps := false)
For every UInt64 capacity $`c` the meter returns successfully exactly
when $`1 ≤ c < 2^{32}` and the fuel is at least 12. The charge is
$`32 + 8c` bytes. The largest accepted capacity costs 34,359,738,392
bytes, well beyond the Wasm32 address space. Larger requests fault
at the third inspection, even though a symbolic derivation still exists.
:::
:::proof "unified-capacity-meter" (uses := "unified-capacity-boundary, unified-meter-at-fuel, unified-capacity-necessity, unified-entry-replay")
Compare replay with the fault at oversized capacity. For a legal,
positive capacity, eleven inspections reach a yielded value and the
twelfth observes it. Meter the same path to obtain the exact charge.
:::

### Filling an Array in place

:::definition "array-push-many" (parent := "contracts") (uses := "unified-capacity-export") (lean := "FirBlueprint.Targets.UnifiedFragment.ArrayMany.entry, FirBlueprint.Targets.UnifiedFragment.ArrayMany.body, FirBlueprint.Targets.UnifiedFragment.ArrayMany.decl, FirBlueprint.Targets.UnifiedFragment.ArrayMany.program, FirBlueprint.Targets.UnifiedFragment.ArrayMany.programTwo, FirBlueprint.Targets.UnifiedFragment.ArrayMany.args") (autoDeps := false)
Create an empty Array with the supplied capacity. Push the capacity value
a fixed number of times, threading each receiver into the next call.
Return the final size.
:::

:::definition "canonical-array-source" (parent := "contracts") (uses := "lcnf_phase_program") (lean := "FirBlueprint.Contracts.ArrayFragment.ArrayProgram, FirBlueprint.Contracts.ArrayFragment.ArrayDecl, FirBlueprint.Contracts.ArrayFragment.CanonicalArrayProgram, FirBlueprint.Contracts.ArrayFragment.CanonicalArrayDecl") (autoDeps := false)
Check uniqueness of declarations and exports, entry lookup, binder
scope and the arities of supported calls. The canonical annotations
fix the object and erased parameters at each Array import.
:::

:::theorem "array-source-parameter-abi" (parent := "execution") (uses := "canonical-array-source") (lean := "FirBlueprint.Targets.ArrayFragment.codeParameterABI") (autoDeps := false)
Code declarations of a canonical Array program retain the object
parameters in the entry ABI.
:::
:::proof "array-source-parameter-abi"
Use the canonical parameter types and retention of each object argument.
:::

:::theorem "array-push-many-checker" (parent := "execution") (uses := "array-push-many, canonical-array-source, unified-program") (lean := "FirBlueprint.Targets.UnifiedFragment.ArrayMany.manyArrayProgram, FirBlueprint.Targets.UnifiedFragment.ArrayMany.manyCanonicalArrayProgram, FirBlueprint.Targets.UnifiedFragment.ArrayMany.bodyChecker") (autoDeps := false)
For any number of pushes the generated source is a canonical Array
program and its body passes the unified checker in the actual entry
parameter scope. Whole-program admission for arbitrary lengths remains
open.
:::
:::proof "array-push-many-checker" (uses := "array-source-parameter-abi")
Induct over the pushes to check the erased and object operands.
Use the distinct numeric binder names to maintain scope, and recover
the capacity operand's kind from the declaration parameter analysis.
:::

:::theorem "array-push-many-budget" (parent := "execution") (uses := "array-push-many") (lean := "FirBlueprint.Targets.UnifiedFragment.ArrayMany.manyPushSourceCall, FirBlueprint.Targets.UnifiedFragment.ArrayMany.manyPushProviderCall, FirBlueprint.Targets.UnifiedFragment.ArrayMany.manyBudget, FirBlueprint.Targets.UnifiedFragment.ArrayMany.manySourceRun") (autoDeps := false)
When the requested number of pushes fits, one Array allocation covers
the pushes. Add the cost of returning the size. For capacities through
536,870,780 the size is immediate and the source returns the push count.
:::
:::proof "array-push-many-budget" (uses := "unified-capacity-boundary")
Induct on the remaining pushes. The receiver is live and unique with one
more free slot at each step. Related provider inputs and a current heap
budget suffice for the physical update.
:::

:::theorem "array-push-two-export" (parent := "execution") (uses := "array-push-many") (tags := "program-instance, retire-after-return") (lean := "FirBlueprint.Targets.UnifiedFragment.ArrayMany.admittedTwo, FirBlueprint.Targets.UnifiedFragment.ArrayMany.capacityBoundSharp, FirBlueprint.Targets.UnifiedFragment.ArrayMany.twoPushAllCapacities") (autoDeps := false)
The two-push program compiles and returns size two for every capacity
from 2 through 536,870,780. One more slot exceeds the fresh address budget.
:::
:::proof "array-push-two-export" (uses := "array-push-many-budget, unified-named-execution")
Check the two-push code and supply its budget to the named export
theorem. The allocation formula establishes both adjacent capacities.
:::

## Counting recursive factorial calls

:::definition "unified-measured-return" (parent := "contracts") (uses := "unified-program-meter, source-fuel-runner") (lean := "FirBlueprint.Targets.UnifiedFragment.Captures.MeasuredReturn") (autoDeps := false)
A measured return fixes a final observation, an exact charge and a
least fuel bound. At each fuel level the meter reports a completed
run exactly when the bound is met, with that observation and charge.
:::

:::theorem "unified-measured-transfer" (parent := "execution") (uses := "unified-measured-return, unified-program, unified-execution-budget, source-fuel-runner") (lean := "FirBlueprint.Targets.UnifiedFragment.Captures.MeasuredReturn.of_run_iff") (autoDeps := false)
For a bound positive-arity entry with a charged derivation, a sharp
threshold for the named interpreter also gives a measured return at
the same threshold and charge.
:::
:::proof "unified-measured-transfer" (uses := "unified-capacity-necessity, unified-entry-replay, unified-meter-exact, source-meter-resume")
The return at the threshold supplies all required Array capacity
checks. Replay the charged steps at any completing fuel level.
Determinism fixes the cost, and erasing the meter rules out earlier
completions.
:::

:::theorem "unified-measured-reserve" (parent := "execution") (uses := "unified-measured-return, unified-invocation-safety") (lean := "FirBlueprint.Targets.UnifiedFragment.Captures.MeasuredReturn.reserve_iff") (autoDeps := false)
At or above the fuel threshold, a reserve is sufficient exactly when
it covers the charge.
:::
:::proof "unified-measured-reserve" (uses := "source-meter-safety, unified-meter-exact")
The deterministic meter fixes the cost of the successful run.
:::

:::definition "unified-factorial-cost" (parent := "contracts") (uses := "unified-program, source-runtime-model") (lean := "FirBlueprint.Targets.UnifiedFragment.Examples.factorialResult, FirBlueprint.Targets.UnifiedFragment.Examples.factorialAllocationBytes") (autoDeps := false)
The showcase's factorial compares the input to zero. At each positive
input it subtracts one, recurses and multiplies on return. Writing
$`A(x)` for the number of bytes allocated to return a natural $`x`,
the total satisfies

$$`C(0)=0,\qquad C(n+1)=A(n)+C(n)+A((n+1)!).`

Comparisons and the two small literals allocate nothing. Each import
adds an event to the source trace.
:::

:::theorem "unified-factorial-fuel" (parent := "execution") (uses := "unified-factorial-cost, source-fuel-runner") (lean := "FirBlueprint.Targets.UnifiedFragment.Examples.factorialRun_iff") (autoDeps := false)
For any natural input represented in the source runtime, assume every
allocated location precedes the fresh-location cursor. The named source
run returns the specified observation exactly from $`18n+11` fuel onward.
:::
:::proof "unified-factorial-fuel" (uses := "source-run-fuel-threshold")
In the base case the body makes nine advances. There are two literal
bindings, three steps for the comparison, a join declaration, a jump,
a case split and a return. Each successor adds eighteen advances.
It uses those same nine steps, three each for subtraction and
multiplication, and three to stage, enter and resume a recursive
call. The outer invocation and the terminal inspection cost one each.
:::

:::theorem "unified-factorial-meter" (parent := "execution") (uses := "unified-execution-budget, unified-factorial-cost, unified-measured-return, concrete-runtime-relation, concrete-export-termination, return-post") (lean := "FirBlueprint.Targets.UnifiedFragment.Examples.factorialExact, FirBlueprint.Targets.UnifiedFragment.Examples.factorialMeteredExport") (autoDeps := false)
The result represents $`n!` and the meter charges exactly $`C(n)`.
One compilation works for every related input with space for that
charge. Its postcondition uses the same full runtime as the recurrence.
:::
:::proof "unified-factorial-meter" (uses := "unified-factorial-fuel, unified-measured-transfer, unified-named-execution")
Match the recursive derivation to the runtime recurrence, then apply
the fixed-fuel equivalence and named execution to that derivation.
:::

:::theorem "unified-factorial-costs" (parent := "execution") (uses := "unified-factorial-cost") (lean := "FirBlueprint.Targets.UnifiedFragment.Examples.FactorialBounds.costs, FirBlueprint.Targets.UnifiedFragment.Examples.factorialCost_mono, FirBlueprint.Targets.UnifiedFragment.Examples.factorialFree_iff") (autoDeps := false)
The charge is nondecreasing. It is zero exactly through input 12.
The last two totals needed to determine the Wasm32 cutoff are
$`C(70201)=4294853840` and $`C(70202)=4294982488`.
:::
:::proof "unified-factorial-costs" (uses := "captured-zero-charge")
Start with $`21!`, which uses two 64-bit limbs. Bound each successive
product above and below by integers times a shared power of $`2^{64}`.
When both bounds grow beyond two limbs, discard a low limb, rounding
the lower bound down and the upper bound up. Advance only when the
bounds certify a single limb count. Charge the exact aligned size at
that width. The kernel checks the intermediate bounds, indices and
totals in blocks of at most 4,096 advances.
:::

:::theorem "unified-factorial-budget" (parent := "execution") (uses := "unified-factorial-cost, concrete-runtime-relation, unified-invocation-safety") (lean := "FirBlueprint.Targets.UnifiedFragment.Examples.factorialBudget_necessary, FirBlueprint.Targets.UnifiedFragment.Examples.factorialBudget_iff, FirBlueprint.Targets.UnifiedFragment.Examples.factorialSafe_limit") (autoDeps := false)
With an initial cursor of 1,024 the address budget fits exactly when
$`n ≤ 70201`. No cursor can accommodate the next charge. At sufficient
fuel a larger input cannot have both a related entry state with space
for the reserve and a safe source run at that reserve.
:::
:::proof "unified-factorial-budget" (uses := "unified-factorial-costs, unified-factorial-meter, unified-measured-reserve")
Use monotonicity on either side of the two consecutive totals.
On the source side the meter forces the same minimum charge.
:::

:::theorem "unified-factorial-range" (parent := "execution") (uses := "unified-factorial-cost, unified-measured-return, concrete-export-termination, return-post") (lean := "FirBlueprint.Targets.UnifiedFragment.Examples.factorialRange") (autoDeps := false)
One validated factorial export in the standard initial store covers
every natural input through 70,201. Supply the word $`2n+1`. The
source result represents $`n!` and the adapted Wasm export
terminates with its full return postcondition. The range is for the
formal address budget. It gives no hardware or engine stack guarantee.
:::
:::proof "unified-factorial-range" (uses := "unified-factorial-budget, unified-factorial-meter")
The input bound ensures an immediate representation and supplies
the complete allocation budget. Use the actual compiler outputs
to instantiate the initial runtime relation.
:::

## Returning a word after recursion

:::definition "unified-showcase-released" (parent := "contracts") (uses := "unified-factorial-cost, source-runtime-model") (lean := "FirBlueprint.Targets.UnifiedFragment.Examples.Showcase.args, FirBlueprint.Targets.UnifiedFragment.Examples.Showcase.answer, FirBlueprint.Targets.UnifiedFragment.Examples.Showcase.dead, FirBlueprint.Targets.UnifiedFragment.Examples.Showcase.optionCell, FirBlueprint.Targets.UnifiedFragment.Examples.Showcase.ProductReleased, FirBlueprint.Targets.UnifiedFragment.Examples.Showcase.Released") (autoDeps := false)
The mixed entry accepts a word and a tagged natural. After the
recursive call it drops the product and then the Option. The Option
and its word box are dead, as is the product if it occupied a source
heap cell. The two decrements preserve the external trace.
:::

:::theorem "unified-showcase-release" (parent := "execution") (uses := "unified-showcase-released, unified-factorial-cost") (lean := "FirBlueprint.Targets.UnifiedFragment.Examples.Showcase.discardFactorial, FirBlueprint.Targets.UnifiedFragment.Examples.Showcase.factorialTrace, FirBlueprint.Targets.UnifiedFragment.Examples.Showcase.release, FirBlueprint.Targets.UnifiedFragment.Examples.Showcase.Released.events") (autoDeps := false)
For any two input words the decrements succeed and the final trace
has $`3n+1` events for natural input $`n`. Releasing the recursive
result preserves every cell from before the call.
:::
:::proof "unified-showcase-release" (uses := "unified-factorial-meter")
A large final product occupies a fresh cell without children. Its
release leaves the original Option and box live. The Option has one
owned field, so its release recursively drops the box. Count the
comparison in the base case and three calls per successor.
:::

:::theorem "unified-showcase-fuel" (parent := "execution") (uses := "unified-showcase-released, unified-execution-budget, unified-measured-return, source-fuel-runner") (lean := "FirBlueprint.Targets.UnifiedFragment.Examples.Showcase.execution, FirBlueprint.Targets.UnifiedFragment.Examples.Showcase.run_iff, FirBlueprint.Targets.UnifiedFragment.Examples.Showcase.measured") (autoDeps := false)
The named source interpreter returns the input word exactly at
fuel $`18n+24` and above. The meter charges the factorial cost plus
80 bytes, including both caller allocations.
:::
:::proof "unified-showcase-fuel" (uses := "unified-showcase-release, unified-factorial-fuel, unified-factorial-meter, source-run-fuel-threshold, unified-measured-transfer")
Ten advances reach the recursive body. Run it under the pending
bind frame. Four advances restore the caller, drop the product,
drop the Option and yield the word. Inspect the terminal state
once and transfer the threshold to the meter.
:::

:::theorem "unified-showcase-range" (parent := "execution") (uses := "unified-showcase-released, unified-measured-return, concrete-runtime-relation, concrete-export-termination, return-post") (lean := "FirBlueprint.Targets.UnifiedFragment.Examples.Showcase.budget_iff, FirBlueprint.Targets.UnifiedFragment.Examples.Showcase.range") (autoDeps := false)
Choose one validated mixed export before supplying either input.
The full charge fits at the initial cursor exactly for $`n` through
70,201. Throughout that range the export returns the original i64
bits, with its store related to the released source runtime.
:::
:::proof "unified-showcase-range" (uses := "unified-factorial-costs, unified-factorial-budget, unified-showcase-fuel, unified-named-execution")
At the upper endpoint the extra 80 bytes still fit. Larger inputs
already exceed the address space for factorial alone. Instantiate
the initial store and read the i64 singleton from the return relation.
:::

## Inspecting products after return

:::definition "unified-product-layout" (parent := "contracts") (uses := "source-runtime-model, unified-factorial-cost, unified-showcase-released") (lean := "FirBlueprint.Targets.UnifiedFragment.Examples.productCell, FirBlueprint.Targets.UnifiedFragment.Examples.products, FirBlueprint.Targets.UnifiedFragment.Examples.factorialValue, FirBlueprint.Targets.UnifiedFragment.Examples.Showcase.dropped, FirBlueprint.Targets.UnifiedFragment.Examples.Showcase.spent") (autoDeps := false)
The first source heap product is $`21!`. Store each later product
at the next location, newest first in the heap list. Dropping a
heap result marks the newest product dead. The caller also marks
the Option and its word box dead.
:::

:::theorem "unified-factorial-payload" (parent := "execution") (uses := "unified-factorial-cost") (lean := "FirBlueprint.Targets.factorialFits_iff, FirBlueprint.Targets.UnifiedFragment.Examples.factorialImmediate_iff, FirBlueprint.Targets.UnifiedFragment.Examples.factorialTagged_iff, FirBlueprint.Targets.UnifiedFragment.Examples.factorialFree_iff_immediate") (autoDeps := false)
A product fits the Wasm immediate payload exactly through $`12!`
and the source tag exactly through $`20!`. The total allocation
charge vanishes precisely when the final product fits an immediate.
:::
:::proof "unified-factorial-payload" (uses := "unified-factorial-costs")
Bracket each payload limit by consecutive factorials and use
monotonicity on both sides. Match the first threshold with the
zero-cost range of the recurrence.
:::

:::theorem "unified-product-heap" (parent := "execution") (uses := "unified-product-layout, unified-factorial-cost, unified-showcase-released") (lean := "FirBlueprint.Targets.UnifiedFragment.Examples.factorialHeap, FirBlueprint.Targets.UnifiedFragment.Examples.Showcase.Released.heap_eq, FirBlueprint.Targets.UnifiedFragment.Examples.Showcase.Released.live, FirBlueprint.Targets.UnifiedFragment.Examples.Showcase.Released.counts, FirBlueprint.Targets.UnifiedFragment.Examples.Showcase.Released.all_dead_iff, FirBlueprint.Targets.UnifiedFragment.Examples.Showcase.Released.product_lookup") (autoDeps := false)
If every predecessor fits a source tag, the recursive call allocates
exactly $`n-20` product cells, using truncated subtraction. After
the mixed caller returns, exactly $`n-21` cells are live. They hold
$`21!` through $`(n-1)!`. All cells are dead precisely for inputs
up to 21.
:::
:::proof "unified-product-heap" (uses := "unified-showcase-release, unified-factorial-payload")
Induct over factorial, appending one new cell at the cursor
for each large product. The two releases change only the last
product, if allocated, and the original pair at locations 0 and 1.
:::

:::theorem "unified-product-event" (parent := "execution") (uses := "unified-product-layout, unified-factorial-cost") (lean := "FirBlueprint.Targets.UnifiedFragment.Examples.factorialEvent") (autoDeps := false)
For $`1 ≤ j ≤ n` and tagged predecessors, multiplication $`j`
appears at offset $`2n+j` from the start of the factorial trace.
It returns the specified representation of $`j!`.
:::
:::proof "unified-product-event" (uses := "unified-product-heap, unified-showcase-release")
Each recursive level adds two events before the inner call and one
after it. The comparison at zero accounts for the first offset
after all subtractions.
:::

:::definition "unified-product-reader" (parent := "contracts") (uses := "natural-operand-decoder, concrete-runtime-relation") (lean := "FirBlueprint.Targets.UnifiedFragment.Examples.Showcase.productWord?, FirBlueprint.Targets.UnifiedFragment.Examples.Showcase.inspectProduct?, FirBlueprint.Targets.UnifiedFragment.Examples.Showcase.ProductTrace") (autoDeps := false)
At offset $`2n+j`, check for a multiplication returning an i32
lane and decode that lane against the final concrete memory.
A missing event, a decoder error and a successful read are distinct.
:::

:::theorem "unified-product-trace" (parent := "execution") (uses := "unified-product-reader, unified-showcase-released, concrete-runtime-relation, concrete-export-termination") (lean := "FirBlueprint.Targets.UnifiedFragment.Examples.Showcase.inspect, FirBlueprint.Targets.UnifiedFragment.Examples.Showcase.persistent, FirBlueprint.Targets.UnifiedFragment.Examples.Showcase.traceRange") (autoDeps := false)
In every sufficiently fuelled run of the mixed export throughout
its initial range, all $`n` multiplication results still decode to
their factorials with one exception. If $`n ≥ 21`, reading the final
product reports a dead object at the very address in its event.
Products 13 through 20 have persistent headers with zero reference
count whenever those products occur.
:::
:::proof "unified-product-trace" (uses := "unified-product-event, unified-product-heap, unified-factorial-payload, natural-operand-decoding, unified-showcase-range")
Transfer the indexed event to the concrete trace. A source tag
larger than the immediate range must be a persistent promotion.
For a source location, look up its live or dead cell. Live cells
supply the checked limbs. A dead cell fails the live header read
before the decoder can read its payload.
:::

## Finding the first failed guard

:::definition "unified-block-policy" (parent := "contracts") (uses := "source-runtime-model") (lean := "FirBlueprint.Targets.UnifiedFragment.BlockPolicy") (autoDeps := false)
A block policy gives an entry condition independent of the runtime and a
condition for code in progress. A direct binding can carry facts about its
result. A suspended continuation must be safe to resume with a fresh result.
:::

:::theorem "unified-block-preservation" (parent := "execution") (uses := "unified-block-policy, executable_evaluation") (lean := "FirBlueprint.Targets.UnifiedFragment.BlockPolicy.reachable") (autoDeps := false)
Every policy holds at the current block of every reachable interpreter
state, with any external handler. The program itself is unchanged.
:::
:::proof "unified-block-preservation"
Record the entry condition for suspended bodies, jump destinations and
saved jump environments. An ordinary value binding or increment uses its
local preservation rule. Returning from a call restores the saved conditions.
:::

:::definition "unified-code-origin" (parent := "contracts") (uses := "source-runtime-model") (lean := "FirBlueprint.Targets.UnifiedFragment.continuation?, FirBlueprint.Targets.UnifiedFragment.Origin") (autoDeps := false)
A block originates in the program if it is a declaration body or
comes from one by taking continuations, join bodies or case arms.
The definition makes no claim that the block can be reached.
:::

:::theorem "unified-origin-reachable" (parent := "execution") (uses := "unified-code-origin, executable_evaluation, unified-program") (lean := "FirBlueprint.Targets.UnifiedFragment.Origin.reachable, FirBlueprint.Targets.UnifiedFragment.Origin.checked") (autoDeps := false)
Starting from any named entry, every interpreter prefix preserves
the program and every current code block originates in it. The
handler is arbitrary. In an admitted program each such block has a
lexical join environment in which it passes the body check.
:::
:::proof "unified-origin-reachable" (uses := "unified-block-preservation")
Carry the origin of saved continuations and their jump destinations
along with the current code. An invocation starts a declaration,
a jump takes a recorded destination and a return restores saved
code. Induct on the origin to recover the lexical check.
:::

:::definition "unified-violation" (parent := "contracts") (uses := "unified-run-guards") (lean := "FirBlueprint.Targets.UnifiedFragment.Diagnostic.Failure, FirBlueprint.Targets.UnifiedFragment.Diagnostic.ExternalAt, FirBlueprint.Targets.UnifiedFragment.Diagnostic.Violation, FirBlueprint.Targets.UnifiedFragment.Diagnostic.failure?") (autoDeps := false)
Report the operand and type of a bad unbox, the arithmetic of an
overflowing increment or retain, or the ownership or capacity of a
failed push. Check ownership first if both push conditions fail.
The evidence for a report refers to the control, environment and heap.
:::

:::theorem "unified-violation-exact" (parent := "execution") (uses := "unified-violation, unified-run-guards") (lean := "FirBlueprint.Targets.UnifiedFragment.Diagnostic.failure?_iff, FirBlueprint.Targets.UnifiedFragment.Diagnostic.Violation.report, FirBlueprint.Targets.UnifiedFragment.Diagnostic.violation_of_bad, FirBlueprint.Targets.UnifiedFragment.Diagnostic.report_iff") (autoDeps := false)
A state produces no report exactly when its local guard holds.
It produces a given report exactly when the corresponding violation
holds, including the reported location or operand.
:::
:::proof "unified-violation-exact"
Invert operand lookup, the Array header and the index calculation.
A retained read selects the fallback on a miss. Each negative check
supplies the data for one violation, which determines the report.
:::

:::definition "unified-first-failure" (parent := "contracts") (uses := "unified-violation, executable_evaluation") (lean := "FirBlueprint.Targets.UnifiedFragment.Diagnostic.first?, FirBlueprint.Targets.UnifiedFragment.Diagnostic.Clear, FirBlueprint.Targets.UnifiedFragment.Diagnostic.First") (autoDeps := false)
Scan the validation run for the first violation at an advancing
step. Its zero-based index counts earlier advances. A terminal
inspection ends the scan without an additional guard check.
:::

:::theorem "unified-first-exact" (parent := "execution") (uses := "unified-first-failure, unified-run-guards, source-fuel-runner") (lean := "FirBlueprint.Targets.UnifiedFragment.Diagnostic.none_iff, FirBlueprint.Targets.UnifiedFragment.Diagnostic.some_iff, FirBlueprint.Targets.UnifiedFragment.Diagnostic.first_at, FirBlueprint.Targets.UnifiedFragment.Diagnostic.First.violates, FirBlueprint.Targets.UnifiedFragment.Diagnostic.none_iff_of_done") (autoDeps := false)
The scan reports exactly the earliest violation within its fuel.
A report at index $`n` persists at every fuel greater than $`n`.
When the run finishes, absence of a report is equivalent to all
reachable advancing steps satisfying their guards.
:::
:::proof "unified-first-exact" (uses := "unified-violation-exact")
Induct on fuel, shifting the residual index by one on a clear
advance. Determinism identifies all shorter prefixes. A terminal
state has no further advance.
:::

:::theorem "unified-local-guard-cost" (parent := "execution") (uses := "unified-run-guards, unified-violation, unified-program, unified-program-meter, source-fuel-runner") (lean := "FirBlueprint.Targets.UnifiedFragment.Recovery.directCost, FirBlueprint.Targets.UnifiedFragment.Recovery.externalCost, FirBlueprint.Targets.UnifiedFragment.guard_iff_charge, FirBlueprint.Targets.UnifiedFragment.Diagnostic.step_iff") (autoDeps := false)
On an admitted named run that returns, each advancing step has a
charge exactly when its own guard holds. The other steps may fail
their guards. This includes nullary entries and cache hits.
:::
:::proof "unified-local-guard-cost" (uses := "unified-origin-reachable, unified-returned-inputs, unified-violation-exact, unified-meter-exact, unified-guards-exact")
Recover the lexical check for a reached let. A direct evaluation
determines its cost. At a saturated external call the residual run
must return, so handler success supplies the operands. In the other
direction a local charge implies its guard.
:::

:::theorem "unified-prefix-guard" (parent := "execution") (uses := "unified-first-failure, unified-program, unified-program-meter, unified-invocation-safety, source-fuel-runner") (lean := "FirBlueprint.Targets.UnifiedFragment.Diagnostic.prefix_iff, FirBlueprint.Targets.UnifiedFragment.Diagnostic.prefix_reserve_iff, FirBlueprint.Targets.UnifiedFragment.Diagnostic.returning_iff, FirBlueprint.Targets.UnifiedFragment.Diagnostic.rejected_iff_first") (autoDeps := false)
For any inspection bound on the same returning invocation,
the meter accepts exactly when the scan finds no violation.
Equivalently some reserve suffices for that prefix. No additional
arity, binding or cache condition is required. At completing fuel
the guards characterize a measured return.
:::
:::proof "unified-prefix-guard" (uses := "unified-first-exact, unified-local-guard-cost, source-meter-safety")
Induct on the inspection bound independently of the return fuel.
At an advance use the local equivalence and extend the path.
At a terminal inspection both checks succeed.
:::

:::theorem "unified-last-accepted" (parent := "execution") (uses := "unified-first-failure, unified-program-meter, unified-invocation-safety, unified-program, source-fuel-runner") (lean := "FirBlueprint.Targets.UnifiedFragment.Diagnostic.last_accepted") (autoDeps := false)
If the scan reports index $`n`, the meter at $`n` yields the state
about to perform that operation and the least reserve for reaching it.
This state witnesses the reported violation. The meter rejects at
exactly the bounds greater than $`n`.
:::
:::proof "unified-last-accepted" (uses := "unified-prefix-guard, unified-first-exact, source-meter-safety")
Read the accepted prefix immediately before failure. The interpreter
is out of fuel at the indicated state. Apply the reserve equivalence
there and persistence of the report at every longer prefix.
:::

:::theorem "unified-push-domain" (parent := "execution") (uses := "unified-run-guards, concrete-runtime-relation, unified-program") (lean := "FirBlueprint.Targets.UnifiedFragment.Diagnostic.pushSuccess_iff, FirBlueprint.Targets.UnifiedFragment.Diagnostic.pushOwnershipFault, FirBlueprint.Targets.UnifiedFragment.Diagnostic.pushCapacityFault") (autoDeps := false)
For a represented live Array and item with the push calling convention,
the concrete provider succeeds exactly for an ordinary, uniquely owned
Array with a spare slot. It reports `expectedObject` on an ownership
failure and `objectFieldOutOfBounds` on a full ordinary unique Array.
:::
:::proof "unified-push-domain" (uses := "unified-array-extension")
Read the represented header and length. The ownership test precedes
the slot bound. In the remaining case use in-place push refinement.
:::

:::theorem "unified-unbox-domain" (parent := "execution") (uses := "source-runtime-model, unified-run-guards") (lean := "FirBlueprint.Targets.UnifiedFragment.unboxCompatible_iff, FirBlueprint.Targets.UnifiedFragment.unboxCounterexample, FirBlueprint.Targets.UnifiedFragment.unboxSupported_empty") (autoDeps := false)
For a successful source unbox the guard is equivalent to the result
having the selected scalar kind. The older Talos predicate
`UnboxSupported` instead requires compatibility for every environment
and heap. No declaration satisfies that requirement.
:::
:::proof "unified-unbox-domain"
Invert the tagged and heap successes separately. For any proposed
kind, bind the operand to a fresh live box of a different kind.
Heap unbox returns the stored value. This refutes the universal
premise even for code whose reached operands all have the right kind.
:::

:::definition "unified-failure-programs" (parent := "contracts") (uses := "unified-program, unified-violation") (lean := "FirBlueprint.Targets.UnifiedFragment.Diagnostic.Examples.Scenario, FirBlueprint.Targets.UnifiedFragment.Diagnostic.Examples.entry, FirBlueprint.Targets.UnifiedFragment.Diagnostic.Examples.program, FirBlueprint.Targets.UnifiedFragment.Diagnostic.Examples.args, FirBlueprint.Targets.UnifiedFragment.Diagnostic.Examples.final, FirBlueprint.Targets.UnifiedFragment.Diagnostic.Examples.answer, FirBlueprint.Targets.UnifiedFragment.Diagnostic.Examples.resultKind, FirBlueprint.Targets.UnifiedFragment.Diagnostic.Examples.index, FirBlueprint.Targets.UnifiedFragment.Diagnostic.Examples.reason, FirBlueprint.Targets.UnifiedFragment.Diagnostic.Examples.fuelNeeded") (autoDeps := false)
Box an input word. Read it at the wrong type, overflow its count by
an increment, overflow by a retained fallback, or push it onto a
shared Array with spare capacity.
:::

:::theorem "unified-failure-indices" (parent := "execution") (uses := "unified-failure-programs, unified-first-failure, unified-invocation-safety, source-fuel-runner, unified-capacity-boundary") (lean := "FirBlueprint.Targets.UnifiedFragment.Diagnostic.Examples.admitted, FirBlueprint.Targets.UnifiedFragment.Diagnostic.Examples.returns, FirBlueprint.Targets.UnifiedFragment.Diagnostic.Examples.diagnostic, FirBlueprint.Targets.UnifiedFragment.Diagnostic.Examples.accepts_iff, FirBlueprint.Targets.UnifiedFragment.Diagnostic.capacityZero") (autoDeps := false)
All four programs are admitted and return on every `UInt64` input.
The unbox and increment fail at index two. The retained fallback
and shared push fail at seven. Exactly the prefixes through these
bounds admit a reserve. In the earlier zero-capacity program the
first failure is the full push at index four.
:::
:::proof "unified-failure-indices" (uses := "unified-prefix-guard, unified-first-exact")
Reduce each source run and the scan through its first report with
the word left symbolic. Extend the result to arbitrary fuel.
:::

:::theorem "unified-failure-boundary" (parent := "execution") (uses := "unified-failure-programs, concrete-runtime-relation, concrete-export-termination, return-post") (lean := "FirBlueprint.Targets.UnifiedFragment.Diagnostic.Examples.entryKind, FirBlueprint.Targets.UnifiedFragment.Diagnostic.Examples.impossible, FirBlueprint.Targets.UnifiedFragment.Diagnostic.Examples.boundary") (autoDeps := false)
For the wrong unbox and both overflows there are compiled exports
with represented inputs and 1,024 bytes of reserve for which a
refined target return is impossible. This covers every final runtime
with the same source observation. The shared push takes a separate
source copy path.
:::
:::proof "unified-failure-boundary" (uses := "unified-source-acceptance, unified-failure-indices, unified-reuse-closure-live-count")
The unbox returns a 64-bit scalar at a 32-bit interface. Both
overflows leave a live count of $`2^{32}`. Every live represented
count fits the 32-bit header, and the observation fixes the heap.
:::

:::definition "increment-boxed" (parent := "contracts") (uses := "unified-program") (lean := "FirBlueprint.Targets.UnifiedFragment.Increment.entry, FirBlueprint.Targets.UnifiedFragment.Increment.program, FirBlueprint.Targets.UnifiedFragment.Increment.body, FirBlueprint.Targets.UnifiedFragment.Increment.initialArgs, FirBlueprint.Targets.UnifiedFragment.Increment.finalRuntime") (autoDeps := false)
Box a 64-bit input, increment its reference count by a fixed natural
number $`k`, and return the box. Its initial count is one.
:::

:::theorem "increment-headroom" (parent := "execution") (uses := "increment-boxed, unified-execution-budget, concrete-export-termination, return-post") (lean := "FirBlueprint.Targets.UnifiedFragment.Increment.admitted, FirBlueprint.Targets.UnifiedFragment.Increment.rawReturns, FirBlueprint.Targets.UnifiedFragment.Increment.execution, FirBlueprint.Targets.UnifiedFragment.Increment.safeExport, FirBlueprint.Targets.UnifiedFragment.Increment.overflowBoundary") (autoDeps := false)
The source returns for every amount and payload. The compiled export
has a refined return on every payload when $`1+k < 2^{32}`. At or
above the boundary no returned store can represent the final count.
:::
:::proof "increment-headroom" (uses := "unified-named-execution, unified-reuse-closure-live-count")
The freshly allocated cell is the only possible receiver. Apply the
count bound once to replay the increment. Conversely the heap relation
would force the final live count into the 32-bit header.
:::

:::definition "increment-sequence" (parent := "contracts") (uses := "increment-boxed") (lean := "FirBlueprint.Targets.UnifiedFragment.IncrementSequence.total, FirBlueprint.Targets.UnifiedFragment.IncrementSequence.incrementChain, FirBlueprint.Targets.UnifiedFragment.IncrementSequence.body, FirBlueprint.Targets.UnifiedFragment.IncrementSequence.declaration, FirBlueprint.Targets.UnifiedFragment.IncrementSequence.program, FirBlueprint.Targets.UnifiedFragment.IncrementSequence.initialArgs, FirBlueprint.Targets.UnifiedFragment.IncrementSequence.initialEnv") (autoDeps := false)
Box an unsigned 64-bit parameter once. Apply a fixed list of
natural increments to that same object and return the pointer.
The list may be empty.
:::

:::theorem "increment-sequence-bound" (parent := "execution") (uses := "increment-sequence, unified-execution-budget, concrete-export-termination, return-post") (lean := "FirBlueprint.Targets.UnifiedFragment.IncrementSequence.admitted, FirBlueprint.Targets.UnifiedFragment.IncrementSequence.sourceRawReturns, FirBlueprint.Targets.UnifiedFragment.IncrementSequence.execution, FirBlueprint.Targets.UnifiedFragment.IncrementSequence.compiledBoundary") (autoDeps := false)
The source eventually returns for every payload and every list of
increments. The compiled export satisfies the refined return
property for all payloads exactly when one plus the total increment
is strictly below $`2^{32}`.
:::
:::proof "increment-sequence-bound" (uses := "unified-named-execution, unified-reuse-closure-live-count")
The remaining increments bound every intermediate count.
Apply the checked execution theorem to this path. Conversely, a
refining final heap must represent the source count in a 32-bit
header. This converse does not identify a particular trap.
:::

:::definition "increment-overflow-case" (parent := "contracts") (uses := "increment-sequence") (lean := "FirBlueprint.Targets.UnifiedFragment.IncrementFirstOverflow.amounts, FirBlueprint.Targets.UnifiedFragment.IncrementFirstOverflow.overflowError, FirBlueprint.Targets.UnifiedFragment.IncrementFirstOverflow.overflowFailure") (autoDeps := false)
Start with count one, add $`2^{32}-2` and then add one. The second
increment asks for the first count outside the header field.
:::

:::theorem "increment-overflow-run" (parent := "execution") (uses := "increment-overflow-case, unified-checked-acceptance") (tags := "program-instance, retain-control") (lean := "FirBlueprint.Targets.UnifiedFragment.IncrementFirstOverflow.total, FirBlueprint.Targets.UnifiedFragment.IncrementFirstOverflow.firstCount, FirBlueprint.Targets.UnifiedFragment.IncrementFirstOverflow.attemptedCount, FirBlueprint.Targets.UnifiedFragment.IncrementFirstOverflow.sourceReturns, FirBlueprint.Targets.UnifiedFragment.IncrementFirstOverflow.sourceFinalReferenceCount, FirBlueprint.Targets.UnifiedFragment.IncrementFirstOverflow.concreteHostFirstOverflow, FirBlueprint.Targets.UnifiedFragment.IncrementFirstOverflow.installedHostFirstOverflow, FirBlueprint.Targets.UnifiedFragment.IncrementFirstOverflow.compiledExportFirstOverflow") (autoDeps := false)
FIR returns with count $`2^{32}` for every payload. On payload 4294967299,
the compiled export traps on the second increment. The host records a
reference-count header overflow at $`2^{32}`. The last header still
contains $`2^{32}-1`.
:::
:::proof "increment-overflow-run" (uses := "increment-sequence-bound")
Follow the source increments and inspect the failing operation in the
installed host. Evaluate the generated export and read the header in the
trap store to distinguish failure of the second increment from the first.
:::

:::definition "increment-import-harness" (parent := "contracts") (uses := "increment-sequence") (lean := "FirBlueprint.Targets.UnifiedFragment.IncrementOverflowTrace.applyPrefix, FirBlueprint.Targets.UnifiedFragment.IncrementOverflowTrace.overflowError, FirBlueprint.Targets.UnifiedFragment.IncrementOverflowTrace.overflowTrap, FirBlueprint.Targets.UnifiedFragment.IncrementOverflowTrace.incrementImport, FirBlueprint.Targets.UnifiedFragment.IncrementOverflowTrace.incrementFunction, FirBlueprint.Targets.UnifiedFragment.IncrementOverflowTrace.incrementExportModule, FirBlueprint.Targets.UnifiedFragment.IncrementOverflowTrace.oneIncrementEnv, FirBlueprint.Targets.UnifiedFragment.IncrementOverflowTrace.incrementSequenceImports, FirBlueprint.Targets.UnifiedFragment.IncrementOverflowTrace.incrementSequenceHosts, FirBlueprint.Targets.UnifiedFragment.IncrementOverflowTrace.incrementSequenceCodeFrom, FirBlueprint.Targets.UnifiedFragment.IncrementOverflowTrace.incrementSequenceCode, FirBlueprint.Targets.UnifiedFragment.IncrementOverflowTrace.incrementSequenceFunction, FirBlueprint.Targets.UnifiedFragment.IncrementOverflowTrace.incrementSequenceModule, FirBlueprint.Targets.UnifiedFragment.IncrementOverflowTrace.incrementSequenceEnv, FirBlueprint.Targets.UnifiedFragment.IncrementOverflowTrace.IncrementRows, FirBlueprint.Targets.UnifiedFragment.IncrementOverflowTrace.failureStore, FirBlueprint.Targets.UnifiedFragment.IncrementOverflowTrace.failureMessage") (autoDeps := false)
Start with a physical box in local zero and run one imported increment
per amount. The explicit test module uses the production increment host
functions. It has no box allocation or result instruction.
:::

:::theorem "increment-import-prefix" (parent := "execution") (uses := "increment-import-harness") (lean := "FirBlueprint.Targets.UnifiedFragment.IncrementOverflowTrace.applyPrefix_boxed, FirBlueprint.Targets.UnifiedFragment.IncrementOverflowTrace.incrementReference_overflow, FirBlueprint.Targets.UnifiedFragment.IncrementOverflowTrace.incrementStep_overflow, FirBlueprint.Targets.UnifiedFragment.IncrementOverflowTrace.incrementStep_ok, FirBlueprint.Targets.UnifiedFragment.IncrementOverflowTrace.incrementSequenceCodeFrom_append, FirBlueprint.Targets.UnifiedFragment.IncrementOverflowTrace.incrementSequenceRows, FirBlueprint.Targets.UnifiedFragment.IncrementOverflowTrace.wasmPrefix, FirBlueprint.Targets.UnifiedFragment.IncrementOverflowTrace.execImportedIncrement_overflow, FirBlueprint.Targets.UnifiedFragment.IncrementOverflowTrace.wasmImportedIncrement_overflow, FirBlueprint.Targets.UnifiedFragment.IncrementOverflowTrace.firstOverflowCall") (autoDeps := false)
A prefix that fits updates the ordinary box header by exactly the total
of the amounts. At the crossing, the trap records the attempted count and
the host retains the prefix heap.
:::
:::proof "increment-import-prefix" (uses := "increment-overflow-case")
Match each local read and call with the corresponding import. Induct on
the prefix, then execute the failing increment with the last paid header.
:::

:::theorem "increment-import-trap" (parent := "execution") (uses := "increment-import-harness") (lean := "FirBlueprint.Targets.UnifiedFragment.IncrementOverflowTrace.wasmSequenceFirstOverflow") (autoDeps := false)
The source program returns for any suffix. Given a resident ordinary
`UInt64` box, a safe prefix and a crossing increment, the Wasm harness
traps before any suffix call. The starting physical count is supplied
separately. This theorem leaves the compiler layout and linking open.
:::
:::proof "increment-import-trap" (uses := "increment-import-prefix, increment-sequence-bound")
Use the unbounded source run for the whole sequence and execute the
import rows through the first failing call.
:::

:::definition "increment-production-layout" (parent := "contracts") (uses := "increment-sequence, increment-import-harness") (lean := "FirBlueprint.Targets.UnifiedFragment.IncrementProductionTrace.incrementBody, FirBlueprint.Targets.UnifiedFragment.IncrementProductionTrace.incrementCallsFrom, FirBlueprint.Targets.UnifiedFragment.IncrementProductionTrace.IncrementCallRow, FirBlueprint.Targets.UnifiedFragment.IncrementProductionTrace.IncrementCallRows, FirBlueprint.Targets.UnifiedFragment.IncrementProductionTrace.CompiledSequenceLayout") (autoDeps := false)
The generated sequence keeps the box in a local. Each amount has an
associated import index, which need not be consecutive or distinct.
The layout records both local slots, the box call and the complete
sequence ending in a return of the box.
:::

:::theorem "increment-production-rows" (parent := "execution") (uses := "increment-production-layout, supported-function-package") (lean := "FirBlueprint.Targets.UnifiedFragment.IncrementProductionTrace.CodeAdapted.incrementChain_eq, FirBlueprint.Targets.UnifiedFragment.IncrementProductionTrace.compiledSequenceLayout_of_adapted, FirBlueprint.Targets.UnifiedFragment.IncrementProductionTrace.concreteIncrementRow, FirBlueprint.Targets.UnifiedFragment.IncrementProductionTrace.concreteIncrementRows") (autoDeps := false)
Given the input and box lookups and the compiler's adaptation equations,
recover the instruction layout. The production resolver installs the
matching typed increment operation at each selected import.
:::
:::proof "increment-production-rows" (uses := "increment-import-prefix")
Invert the compiled box and the instruction sequence, then relate each
runtime call index to the concrete resolver's function table.
:::

:::theorem "increment-production-call" (parent := "execution") (uses := "increment-production-layout") (lean := "FirBlueprint.Targets.UnifiedFragment.IncrementProductionTrace.wasmPrefixResolved, FirBlueprint.Targets.UnifiedFragment.IncrementProductionTrace.execResolvedIncrement_overflow, FirBlueprint.Targets.UnifiedFragment.IncrementProductionTrace.execResolvedIncrementLocalGet_overflow, FirBlueprint.Targets.UnifiedFragment.IncrementProductionTrace.compiledIncrementCall_overflow") (autoDeps := false)
A successful physical prefix runs at depth one from the boxed local
and leaves exactly the predicted heap. At a selected overflowing call
on a live ordinary, nonpersistent box, the trap preserves the entire
heap and its header. This local calculation assumes the box is present.
:::
:::proof "increment-production-call" (uses := "increment-production-rows, increment-import-prefix")
Read the local before each operation and invert the resolved import.
The explicit fault store changes the failure field while retaining
the original heap.
:::

:::theorem "increment-production-prefix" (parent := "execution") (uses := "increment-production-layout") (lean := "FirBlueprint.Targets.UnifiedFragment.IncrementProductionTrace.compiledPrefixFirstOverflow") (autoDeps := false)
Starting with a related ordinary box in the generated local, split
the import indices alongside the amounts at the first overflow.
Execution at depth one reaches the exact paid header, traps with
the attempted count and retains that header and heap.
:::
:::proof "increment-production-prefix" (uses := "increment-production-call, increment-production-rows, increment-import-prefix")
Use the header relation to pay the whole safe prefix. Split the
resolver rows at the same position, execute the prefix and apply
the failing call calculation to the resulting live header.
:::

:::theorem "zero-push-rejection" (parent := "execution") (uses := "unified-capacity-export, concrete-runtime-relation") (tags := "program-instance, retain-control") (lean := "FirBlueprint.Targets.UnifiedFragment.Capacity.zeroPushProviderRejects") (autoDeps := false)
At capacity zero the source grows the Array and returns one. The
installed provider constructs a related empty Array, then rejects
the push at index zero with a field bounds error.
:::
:::proof "zero-push-rejection" (uses := "unified-capacity-boundary, unified-push-domain")
Use the receiver returned by the empty allocation in the next request.
Its capacity is still zero, so the first push has no writable slot.
:::

:::definition "zero-push-fault" (parent := "contracts") (uses := "unified-capacity-export") (lean := "FirBlueprint.Targets.UnifiedFragment.Capacity.zeroCapacityPushFailure") (autoDeps := false)
A zero-capacity push requests field zero in an object with no slots.
:::

:::theorem "zero-push-run" (parent := "execution") (uses := "zero-push-fault, unified-checked-acceptance") (tags := "program-instance, retain-control") (lean := "FirBlueprint.Targets.UnifiedFragment.Capacity.zeroCapacityCompiledExportTraps") (autoDeps := false)
The generated export traps at the push from the module's actual initial
store. The failure records the field bounds error. Only the empty Array
allocation advances the cursor.
:::
:::proof "zero-push-run" (uses := "zero-push-rejection")
Execute the resolved imports in order. Pass the empty allocation's
result to the next call and propagate the host trap through the body.
:::

:::definition "array-capacity-fault" (parent := "contracts") (uses := "unified-capacity-export") (lean := "FirBlueprint.Targets.UnifiedFragment.Capacity.firstTooLargeCapacity, FirBlueprint.Targets.UnifiedFragment.Capacity.allocationHostFailure, FirBlueprint.Targets.UnifiedFragment.Capacity.allocationFailureMessage") (autoDeps := false)
The first excessive capacity is 536,870,781. The allocation failure records
the requested end address in both the structured error and the message.
:::

:::theorem "array-capacity-trap" (parent := "execution") (uses := "array-capacity-fault") (tags := "program-instance, retain-control") (lean := "FirBlueprint.Targets.UnifiedFragment.Capacity.firstTooLargeCapacity_fitsImmediate, FirBlueprint.Targets.UnifiedFragment.Capacity.firstTooLargeCapacityFacts, FirBlueprint.Targets.UnifiedFragment.Capacity.everyAddressSpaceExhaustingImmediateCompiledExportTraps, FirBlueprint.Targets.UnifiedFragment.Capacity.firstTooLargeCapacityCompiledExportTraps") (autoDeps := false)
For every immediate capacity from 536,870,781 through 2,147,483,647 the
compiled one-push export traps at the empty allocation. The cursor and
trace remain initial. At the first such capacity the requested end is
eight bytes beyond the address space.
:::
:::proof "array-capacity-trap" (uses := "unified-checked-acceptance, unified-capacity-boundary")
Compute the end address from the initial cursor, header and slot count.
Run the resolved allocation import and propagate the failure through the
compiled body before the push can execute.
:::

:::theorem "array-positive-imports" (parent := "execution") (uses := "unified-capacity-export") (lean := "FirBlueprint.Targets.UnifiedFragment.Capacity.positiveCapacityThreeImportsReturn") (autoDeps := false)
For a positive immediate capacity through 536,870,780, the compiled
module's three installed imports succeed in order at fuel 64. Each call
starts on the store left by the preceding one. The final size is one.
:::
:::proof "array-positive-imports" (uses := "unified-capacity-boundary, unified-push-domain")
Build the empty Array with its exact capacity, use the spare slot
and apply the size operation. Match each provider response to the
concrete import and its physical arguments.
:::

:::definition "array-immediate-runner" (parent := "contracts") (uses := "unified-capacity-export, unified-checked-acceptance") (lean := "FirBlueprint.Targets.UnifiedFragment.Capacity.runImmediate") (autoDeps := false)
Compile the one-push program, look up its export, encode the capacity
as an immediate and run it from the actual initial module store.
:::

:::theorem "array-immediate-iff" (parent := "execution") (uses := "array-immediate-runner, numeric-depth-test") (lean := "FirBlueprint.Targets.UnifiedFragment.Capacity.runImmediate_eq, FirBlueprint.Targets.UnifiedFragment.Capacity.immediate_depth, FirBlueprint.Targets.UnifiedFragment.Capacity.positive_immediate, FirBlueprint.Targets.UnifiedFragment.Capacity.immediate_success_iff") (autoDeps := false)
For every immediate capacity, the compiled export succeeds exactly
at positive gas and capacities from 1 through 536,870,780 inclusive.
Success refines the source return of one. Zero gas yields fuel
exhaustion. All positive gas settings produce the same outcome.
:::
:::proof "array-immediate-iff" (uses := "numeric-depth, unified-named-execution, unified-capacity-boundary, zero-push-run, array-capacity-trap")
Check that each call in the generated function is an import.
Bring the positive-capacity simulation down to depth one and use
the same depth calculation to exclude success on either trap branch.
:::

:::definition "diagnostic-wasm-results" (parent := "contracts") (uses := "unified-failure-programs, concrete-runtime-relation") (lean := "FirBlueprint.Targets.UnifiedFragment.Diagnostic.Examples.start, FirBlueprint.Targets.UnifiedFragment.Diagnostic.Examples.input, FirBlueprint.Targets.UnifiedFragment.Diagnostic.Examples.charged, FirBlueprint.Targets.UnifiedFragment.Diagnostic.Examples.fault, FirBlueprint.Targets.UnifiedFragment.Diagnostic.Examples.Expected") (autoDeps := false)
Run each export at input $`2^{32}+3`. Use the module's actual initial
store and host tables with a zeroed host heap extending 128 bytes
beyond the base. Record the returned lanes or host failure and the
allocation cursor.
:::

:::theorem "diagnostic-prefix-cost" (parent := "execution") (uses := "unified-failure-programs, diagnostic-wasm-results, unified-invocation-safety, unified-program-meter") (lean := "FirBlueprint.Targets.UnifiedFragment.Diagnostic.Examples.prefixCost, FirBlueprint.Targets.UnifiedFragment.Diagnostic.Examples.lastReserve") (autoDeps := false)
For every input the last accepted prefix costs 40 bytes before the
wrong unbox or increment, 72 before the retained fallback and 80
before the shared push. These are the least reserves for the prefixes.
:::
:::proof "diagnostic-prefix-cost" (uses := "unified-failure-indices, unified-last-accepted")
Compute the prefix meter with the input word symbolic. Identify
its charge with the least reserve from the first report.
:::

:::theorem "diagnostic-wasm-runs" (parent := "execution") (uses := "diagnostic-wasm-results, concrete-export-termination, return-post, source-fuel-runner") (lean := "FirBlueprint.Targets.UnifiedFragment.Diagnostic.Examples.ready, FirBlueprint.Targets.UnifiedFragment.Diagnostic.Examples.computed, FirBlueprint.Targets.UnifiedFragment.Diagnostic.Examples.consequences") (autoDeps := false)
All four programs return in the source interpreter. At every Wasm
fuel bound of at least 64 the wrong unbox returns the entire i64 word
at the i32 interface. Both count overflows trap with the offending
value $`2^{32}`. The shared push traps with `expectedObject`.
Each cursor advance equals the last accepted prefix charge.
None of these runs gives a refined return for the source observation.
:::
:::proof "diagnostic-wasm-runs" (uses := "unified-source-acceptance, unified-failure-indices, unified-failure-boundary, diagnostic-prefix-cost")
Establish the empty heap relation and 1,024 bytes of address space.
Reuse the compiler validation theorem, then kernel-reduce the actual
adapted exports and resolved imports. Fuel monotonicity fixes each
outcome. A trap excludes success and the returning case has the
wrong result kind.
:::

## Retaining an Array element or the fallback

:::definition "array-read-selection" (parent := "contracts") (uses := "concrete-runtime-relation, unified-run-guards") (lean := "FirBlueprint.Targets.UnifiedFragment.RetainedRead.Live, FirBlueprint.Targets.UnifiedFragment.RetainedRead.Full, FirBlueprint.Targets.UnifiedFragment.RetainedRead.Selected") (autoDeps := false)
Select the element at the given natural index when it is in range.
Otherwise select the fallback. A live selection can overflow on retain
only when it points to an ordinary heap cell at maximum count.
:::

:::theorem "array-read-domain" (parent := "execution") (uses := "array-read-selection, increment-overflow-case") (lean := "FirBlueprint.Targets.UnifiedFragment.RetainedRead.retain, FirBlueprint.Targets.UnifiedFragment.RetainedRead.select, FirBlueprint.Targets.UnifiedFragment.RetainedRead.outcome, FirBlueprint.Targets.UnifiedFragment.RetainedRead.success_iff, FirBlueprint.Targets.UnifiedFragment.RetainedRead.error_iff") (autoDeps := false)
Given a represented request and a live selected value, the installed
provider succeeds exactly when the selected cell is not full. Failure
is precisely the reference-count overflow. Either way the source can
retain the selection. No count bound on unselected values is needed.
:::
:::proof "array-read-domain" (uses := "increment-overflow-run, unified-array-extension")
Use the borrowed read for an in-range index and the supplied fallback
otherwise. The provider skips tags and persistent cells. For an ordinary
cell, identify the concrete header and check the next count.
:::

:::definition "array-read-credits" (parent := "contracts") (uses := "array-read-selection") (lean := "FirBlueprint.Targets.UnifiedFragment.RetainedRead.Credits, FirBlueprint.Targets.UnifiedFragment.RetainedRead.Preserves") (autoDeps := false)
An ordinary cell at count $`r` admits $`2^{32}-1-r` further retains.
A tagged or persistent value has no finite limit. A count update
preserves the live status and contents of the old cells.
:::

:::theorem "array-read-stable" (parent := "execution") (uses := "array-read-credits") (lean := "FirBlueprint.Targets.UnifiedFragment.RetainedRead.credits, FirBlueprint.Targets.UnifiedFragment.RetainedRead.Credits.live, FirBlueprint.Targets.UnifiedFragment.RetainedRead.Credits.full_iff, FirBlueprint.Targets.UnifiedFragment.RetainedRead.Credits.after, FirBlueprint.Targets.UnifiedFragment.RetainedRead.Preserves.selected") (autoDeps := false)
Every represented live selection has such a limit or is unrestricted.
Each successful retain consumes one unit of a finite limit. The same
arguments select the same value again even if it aliases the receiver
or the index.
:::
:::proof "array-read-stable" (uses := "unified-reuse-closure-live-count")
The count update changes neither the Array contents nor the natural
at the index location. Reuse both lookups after the update.
:::

:::definition "array-read-module" (parent := "contracts") (uses := "unified-program, array-read-selection") (lean := "FirBlueprint.Targets.UnifiedFragment.RetainedRead.entry, FirBlueprint.Targets.UnifiedFragment.RetainedRead.body, FirBlueprint.Targets.UnifiedFragment.RetainedRead.declaration, FirBlueprint.Targets.UnifiedFragment.RetainedRead.program, FirBlueprint.Targets.UnifiedFragment.RetainedRead.operation, FirBlueprint.Targets.UnifiedFragment.RetainedRead.machine, FirBlueprint.Targets.UnifiedFragment.RetainedRead.Layout, FirBlueprint.Targets.UnifiedFragment.RetainedRead.request, FirBlueprint.Targets.UnifiedFragment.RetainedRead.physical, FirBlueprint.Targets.UnifiedFragment.RetainedRead.arguments, FirBlueprint.Targets.UnifiedFragment.RetainedRead.advance") (autoDeps := false)
The entry accepts a fallback, receiver and index. Its only import is
`Array.get!Internal`. The generated body inserts the erased type slot
before the three arguments.
:::

:::theorem "array-read-compiled" (parent := "execution") (uses := "array-read-module, unified-checked-acceptance, increment-overflow-case") (lean := "FirBlueprint.Targets.UnifiedFragment.RetainedRead.admitted, FirBlueprint.Targets.UnifiedFragment.RetainedRead.compiled, FirBlueprint.Targets.UnifiedFragment.RetainedRead.success, FirBlueprint.Targets.UnifiedFragment.RetainedRead.failure") (autoDeps := false)
The production compiler generates this layout. A successful provider
call produces one physical result and appends the event. An overflow
traps in the export and leaves the runtime unchanged.
:::
:::proof "array-read-compiled"
Identify the lowered function and resolved import. Run the wrapper
at depth one, reversing the operand stack at the call boundary.
:::

:::definition "array-read-many" (parent := "contracts") (uses := "array-read-module, array-read-credits") (lean := "FirBlueprint.Targets.UnifiedFragment.RetainedRead.run, FirBlueprint.Targets.UnifiedFragment.RetainedRead.evaluate?, FirBlueprint.Targets.UnifiedFragment.RetainedRead.Ready, FirBlueprint.Targets.UnifiedFragment.RetainedRead.Enough, FirBlueprint.Targets.UnifiedFragment.RetainedRead.Answers") (autoDeps := false)
Call the same compiled export repeatedly, retaining the answers and
reusing the store. A successful report lists a physical representation
of the selection for every call.
:::

:::theorem "array-read-limit" (parent := "execution") (uses := "array-read-many, increment-overflow-case") (lean := "FirBlueprint.Targets.UnifiedFragment.RetainedRead.Ready.step, FirBlueprint.Targets.UnifiedFragment.RetainedRead.Ready.stop, FirBlueprint.Targets.UnifiedFragment.RetainedRead.repeated, FirBlueprint.Targets.UnifiedFragment.RetainedRead.exhausted, FirBlueprint.Targets.UnifiedFragment.RetainedRead.evaluate_success, FirBlueprint.Targets.UnifiedFragment.RetainedRead.evaluate_trap, FirBlueprint.Targets.UnifiedFragment.RetainedRead.evaluate_iff") (autoDeps := false)
The runner succeeds exactly when the requested number of reads fits
the remaining limit. Otherwise it traps after exactly that many
successful events. Neither successful reads nor the trap allocate.
:::
:::proof "array-read-limit" (uses := "array-read-domain, array-read-stable, array-read-compiled")
Induct on the successful prefix. The next invocation starts in a
related heap with the same selection and updated count. At zero
remaining retains, propagate the overflow through the actual import.
:::

:::definition "array-read-input" (parent := "contracts") (uses := "array-read-many, address-space") (lean := "FirBlueprint.Targets.UnifiedFragment.RetainedRead.Small, FirBlueprint.Targets.UnifiedFragment.RetainedRead.encode, FirBlueprint.Targets.UnifiedFragment.RetainedRead.elements, FirBlueprint.Targets.UnifiedFragment.RetainedRead.prepare, FirBlueprint.Targets.UnifiedFragment.RetainedRead.source, FirBlueprint.Targets.UnifiedFragment.RetainedRead.selectedValue, FirBlueprint.Targets.UnifiedFragment.RetainedRead.allowance, FirBlueprint.Targets.UnifiedFragment.RetainedRead.readMany?, FirBlueprint.Targets.UnifiedFragment.RetainedRead.answer, FirBlueprint.Targets.UnifiedFragment.RetainedRead.Fits") (autoDeps := false)
Start with an Array of immediate naturals. Allocate its requested
capacity and add an initial number of references. Use the receiver
itself for the fallback. A missing result at setup records failure
before any read can run.
:::

:::theorem "array-read-setup" (parent := "execution") (uses := "array-read-input, concrete-runtime-relation") (lean := "FirBlueprint.Targets.UnifiedFragment.RetainedRead.allocate, FirBlueprint.Targets.UnifiedFragment.RetainedRead.prepare_ok, FirBlueprint.Targets.UnifiedFragment.RetainedRead.ready, FirBlueprint.Targets.UnifiedFragment.RetainedRead.prepared_only_if, FirBlueprint.Targets.UnifiedFragment.RetainedRead.starts_iff") (autoDeps := false)
The runner starts exactly when the capacity covers the input, the
allocation fits and the initial count fits in 32 bits. The new
receiver starts at the heap base.
:::
:::proof "array-read-setup" (uses := "array-read-compiled")
Allocate the physical extent, write the logical prefix, extend the
witness and increment the new header. Conversely inspect the successful
allocation and the checked header write to recover the bounds.
:::

:::theorem "array-read-fresh" (parent := "execution") (uses := "array-read-input, increment-overflow-case") (lean := "FirBlueprint.Targets.UnifiedFragment.RetainedRead.read_many, FirBlueprint.Targets.UnifiedFragment.RetainedRead.read_overflow, FirBlueprint.Targets.UnifiedFragment.RetainedRead.read_many_iff") (autoDeps := false)
In range, all reads return the encoded element, even at a saturated
receiver count. Outside the Array, each read returns the receiver
address while $`1+e+n<2^{32}`, where $`e` is the initial extra count
and $`n` the number of reads. Beyond that bound the export traps
after $`2^{32}-2-e` successful calls.
:::
:::proof "array-read-fresh" (uses := "array-read-setup, array-read-limit")
The fresh witness contains no promoted tags and maps the receiver
to the base address. Thus each semantic answer determines its exact
physical word. Apply the repeated-read theorem with this selection.
:::

### Changing indices while retaining earlier results

:::definition "array-read-source" (parent := "contracts") (uses := "array-read-input") (lean := "FirBlueprint.Targets.UnifiedFragment.RetainedRead.sourceArgs, FirBlueprint.Targets.UnifiedFragment.RetainedRead.event, FirBlueprint.Targets.UnifiedFragment.RetainedRead.charge, FirBlueprint.Targets.UnifiedFragment.RetainedRead.traced, FirBlueprint.Targets.UnifiedFragment.RetainedRead.executeToEnd?, FirBlueprint.Targets.UnifiedFragment.RetainedRead.sourceReads?, FirBlueprint.Targets.UnifiedFragment.RetainedRead.misses") (autoDeps := false)
Use the receiver as the fallback and feed a list of indices to the same entry.
Each invocation starts with the entire runtime left by the preceding one.
Count just those reads that select the fallback.
:::

:::theorem "array-read-source-run" (parent := "execution") (uses := "array-read-source") (lean := "FirBlueprint.Targets.UnifiedFragment.RetainedRead.sourceRetain, FirBlueprint.Targets.UnifiedFragment.RetainedRead.executeToEnd_sound, FirBlueprint.Targets.UnifiedFragment.RetainedRead.source_state, FirBlueprint.Targets.UnifiedFragment.RetainedRead.source_read, FirBlueprint.Targets.UnifiedFragment.RetainedRead.source_reads, FirBlueprint.Targets.UnifiedFragment.RetainedRead.misses_eq") (autoDeps := false)
For any Array that fits its declared capacity, the source interpreter returns
in six steps per call, even when the receiver's count passes the Wasm limit.
Each miss adds one reference and every call records its arguments and result.
:::
:::proof "array-read-source-run" (uses := "array-read-selection")
Evaluate the wrapper up to the external request. In range, retaining the
tagged element leaves the heap alone. Otherwise update the receiver.
Resume the continuation and thread the final state through the remaining
calls. The number of increments is the number of out-of-range indices.
:::

:::definition "array-read-index-list" (parent := "contracts") (uses := "array-read-source, array-read-module") (lean := "FirBlueprint.Targets.UnifiedFragment.RetainedRead.runIndices, FirBlueprint.Targets.UnifiedFragment.RetainedRead.batch?, FirBlueprint.Targets.UnifiedFragment.RetainedRead.Active, FirBlueprint.Targets.UnifiedFragment.RetainedRead.FirstMiss, FirBlueprint.Targets.UnifiedFragment.RetainedRead.Agrees") (autoDeps := false)
The Wasm runner forwards the physical store and retains each returned word.
The first unaffordable read selects the fallback after the preceding
misses have filled the reference count. In-range reads may still occur
between the last successful increment and the trap.
:::

:::theorem "array-read-active" (parent := "execution") (uses := "array-read-index-list") (lean := "FirBlueprint.Targets.UnifiedFragment.RetainedRead.selection, FirBlueprint.Targets.UnifiedFragment.RetainedRead.start, FirBlueprint.Targets.UnifiedFragment.RetainedRead.Active.step, FirBlueprint.Targets.UnifiedFragment.RetainedRead.Active.stop, FirBlueprint.Targets.UnifiedFragment.RetainedRead.Active.finish, FirBlueprint.Targets.UnifiedFragment.RetainedRead.first_miss, FirBlueprint.Targets.UnifiedFragment.RetainedRead.Active.failAt") (autoDeps := false)
Every successful prefix preserves the runtime relation, including the
arguments and results in the trace. The first unpaid fallback traps
without appending a successful event.
:::
:::proof "array-read-active" (uses := "array-read-domain, array-read-source-run, array-read-compiled, array-read-setup")
Reuse the mapping of the receiver for each new request. The stored count
tracks the number of misses and the typed request extends the trace
relation. Split at the first missed increment that no longer fits.
:::

:::theorem "array-read-comparison" (parent := "execution") (uses := "array-read-index-list") (lean := "FirBlueprint.Targets.UnifiedFragment.RetainedRead.batch_starts, FirBlueprint.Targets.UnifiedFragment.RetainedRead.batch_success, FirBlueprint.Targets.UnifiedFragment.RetainedRead.batch_overflow, FirBlueprint.Targets.UnifiedFragment.RetainedRead.batch_iff, FirBlueprint.Targets.UnifiedFragment.RetainedRead.batch_trap_iff") (autoDeps := false)
Once setup succeeds, the compiled batch returns exactly when the initial
count plus the number of misses is below two to the power 32. The source
and target return related values in order. If a retain overflows, the
trace length locates the offending index. The source interpreter returns
the receiver there with count exactly two to the power 32.
:::
:::proof "array-read-comparison" (uses := "array-read-active, array-read-source-run")
Compare the two runs using the same successful prefix. On a trap relate
the final physical runtime to the source state immediately before the
unpaid read, then evaluate that read on the source alone.
:::

## Typed unboxing for all scalar kinds

:::theorem "unbox-admission-exclusion" (parent := "execution") (uses := "reuse-budgeted-direct, admission-interface") (lean := "FirBlueprint.Targets.UnifiedFragment.UnboxFrame.excluded, FirBlueprint.Targets.UnifiedFragment.UnboxFrame.excludedReuse, FirBlueprint.Targets.UnifiedFragment.UnboxFrame.excludedStep") (autoDeps := false)
Neither the ownership nor the reuse direct family admits an unbox.
No structured code step admission exists for a let that unboxes,
for any cost, operand, heap or context.
:::
:::proof "unbox-admission-exclusion" (uses := "unified-unbox-domain")
Invert the operation disjunctions. The only syntactically matching
direct case needs the impossible universal premise. External and
internal calls, cache access and effects have different syntax.
:::

:::definition "typed-unbox-frame" (parent := "contracts") (uses := "concrete-state-relation, direct-let-allocation-cost, unified-run-guards") (lean := "FirBlueprint.Targets.UnifiedFragment.UnboxFrame.Reads, FirBlueprint.Targets.UnifiedFragment.UnboxFrame.Typed, FirBlueprint.Targets.UnifiedFragment.UnboxFrame.Resource, FirBlueprint.Targets.UnifiedFragment.UnboxFrame.Frame, FirBlueprint.Targets.UnifiedFragment.UnboxFrame.Selected, FirBlueprint.Targets.UnifiedFragment.UnboxFrame.single, FirBlueprint.Targets.UnifiedFragment.UnboxFrame.Spine") (autoDeps := false)
Mark the local identifiers and scalar kinds that a sequence of
unboxes may read. For each marked pair require successful reads in
the current environment to have that kind. The frame carries this
property, local slot counts and a chosen condition on the concrete
runtime, witness and remaining bytes. The declaration check supplies
the compiler equations for a marked pair.
:::

:::theorem "typed-unbox-law" (parent := "execution") (uses := "typed-unbox-frame, supported-function-package") (lean := "FirBlueprint.Targets.UnifiedFragment.UnboxFrame.single_iff, FirBlueprint.Targets.UnifiedFragment.UnboxFrame.Typed.bindScalar, FirBlueprint.Targets.UnifiedFragment.UnboxFrame.runtimeLaw, FirBlueprint.Targets.UnifiedFragment.UnboxFrame.flat") (autoDeps := false)
On a single successful read the frame's typing condition is exactly
operand compatibility. For this class of declarations the production
cost-indexed direct-let law holds, and each adapted read followed by
its result binding is flat.
:::
:::proof "typed-unbox-law" (uses := "unified-unbox-domain")
Resolve the compiler-selected object slot and invoke the typed host
read. The read costs zero and preserves the concrete runtime and witness.
Binding the scalar result preserves marked reads. A shadowing scalar
cannot itself be unboxed successfully.
:::

:::theorem "typed-unbox-spine" (parent := "execution") (uses := "typed-unbox-frame, supported-export-package, concrete-export-termination, return-post") (lean := "FirBlueprint.Targets.UnifiedFragment.UnboxFrame.spineExport") (autoDeps := false)
A sequence of selected unboxes ending in a return, with a related
entry and the typed frame, gives both a source evaluation and a
refined export return with the caller's stack tail preserved.
:::
:::proof "typed-unbox-spine" (uses := "typed-unbox-law")
Apply the cost-indexed sequence rule to the compiled body. It
has no external calls. Use the export's exact return rule on the
resulting execution proof.
:::

:::definition "typed-unbox-program" (parent := "contracts") (uses := "lcnf_phase_program, abi-kinds-and-carriers") (lean := "FirBlueprint.Targets.UnifiedFragment.UnboxFrame.Entry.program, FirBlueprint.Targets.UnifiedFragment.UnboxFrame.Entry.declaration, FirBlueprint.Targets.UnifiedFragment.UnboxFrame.Entry.binder, FirBlueprint.Targets.UnifiedFragment.UnboxFrame.Entry.body, FirBlueprint.Targets.UnifiedFragment.UnboxFrame.Entry.env") (autoDeps := false)
For each of UInt8, UInt16, UInt32, UInt64, USize, Float32 and Float,
generate a unary object entry that unboxes its parameter at the
chosen type and returns the scalar.
:::

:::theorem "typed-unbox-compiler" (parent := "execution") (uses := "typed-unbox-program, typed-unbox-frame, supported-export-package") (lean := "FirBlueprint.Targets.UnifiedFragment.UnboxFrame.Entry.compiler, FirBlueprint.Targets.UnifiedFragment.UnboxFrame.Entry.sources, FirBlueprint.Targets.UnifiedFragment.UnboxFrame.Entry.selected, FirBlueprint.Targets.UnifiedFragment.UnboxFrame.Entry.rowExists") (autoDeps := false)
Every entry passes the production support, lowering, validation,
adaptation and resolution checks. The generated declaration and
export agree on the function, and the actual binding is selected.
:::
:::proof "typed-unbox-compiler" (uses := "supported-function-package")
Evaluate the finite compiler cases. Recover the declaration row
from the pipeline and reconstruct the parameter and result slots
from its local collection and refinement equations.
:::

:::theorem "typed-unbox-source" (parent := "execution") (uses := "typed-unbox-program, source-fuel-runner, typed-unbox-frame") (lean := "FirBlueprint.Targets.UnifiedFragment.UnboxFrame.Entry.spine, FirBlueprint.Targets.UnifiedFragment.UnboxFrame.Entry.named, FirBlueprint.Targets.UnifiedFragment.UnboxFrame.Entry.named_iff") (autoDeps := false)
A named return occurs exactly for a successful semantic unbox
and at least four inspections. The observation records the unchanged
runtime and the value read. This read supplies the single-let sequence.
:::
:::proof "typed-unbox-source" (uses := "source-run-fuel-threshold")
Reduce the entry and binding. A failed read yields a fault.
Successful reads proceed through return and terminal inspection.
:::

:::theorem "typed-unbox-export" (parent := "execution") (uses := "typed-unbox-program, concrete-runtime-relation, physical-value-relation, concrete-export-termination, return-post") (lean := "FirBlueprint.Targets.UnifiedFragment.UnboxFrame.Entry.precise, FirBlueprint.Targets.UnifiedFragment.UnboxFrame.Entry.exportOfRow, FirBlueprint.Targets.UnifiedFragment.UnboxFrame.Entry.compiled") (autoDeps := false)
Fix one compiled export per kind. For any represented operand and
related initial store with a clear failure flag, a successful named
return has a matching refined export return if and only if the
operand is compatible. The physical result has the exact scalar bits
and preserves any caller tail. No allocation reserve is needed.
:::
:::proof "typed-unbox-export" (uses := "typed-unbox-compiler, typed-unbox-spine, typed-unbox-source, unified-unbox-domain")
Construct the entry frame from the generated parameter binding.
Use the sequence theorem with the trivial resource condition.
Inverting the scalar relation fixes both kind and bits. Conversely
a refined return forces the observed scalar to have the declared kind.
:::

:::theorem "typed-unbox-roundtrip" (parent := "execution") (uses := "typed-unbox-program, concrete-runtime-relation, return-post") (lean := "FirBlueprint.Targets.UnifiedFragment.UnboxFrame.Entry.boxed, FirBlueprint.Targets.UnifiedFragment.UnboxFrame.Entry.bytes, FirBlueprint.Targets.UnifiedFragment.UnboxFrame.Entry.prepare, FirBlueprint.Targets.UnifiedFragment.UnboxFrame.Entry.bytes_eq, FirBlueprint.Targets.UnifiedFragment.UnboxFrame.Entry.host, FirBlueprint.Targets.UnifiedFragment.UnboxFrame.Entry.roundTrip") (autoDeps := false)
The host box operation on a fresh module store prepares a represented
input for every bit pattern of all seven kinds. The named source
and compiled unbox both recover the scalar, including floating-point
NaN payloads. Preparation costs zero for taggable immediate payloads
and 40 bytes otherwise.
:::
:::proof "typed-unbox-roundtrip" (uses := "typed-unbox-export, typed-unbox-source")
Split the source boxing policy at the tagged bound and apply
concrete boxing refinement. In the tagged case use the payload
round trip. In the heap case read the newly allocated cell.
The resulting operand meets the exact export criterion.
:::

## Two counterexamples to the validation argument

The first fails at a well-typed read even though the generated reader
works. The second rules out the proposed return theorem itself on a
different input. Both examples use real compilations. They leave the
{bpref "conditional-return"}[consumer of admission] intact.

:::theorem "reader-finite-runtime" (parent := "execution") (uses := "typed-unbox-program, finite-runtime") (lean := "FirBlueprint.Targets.UnifiedFragment.UnboxFrame.Entry.noInitializers, FirBlueprint.Targets.UnifiedFragment.UnboxFrame.Entry.cacheEmpty, FirBlueprint.Targets.UnifiedFragment.UnboxFrame.Entry.onlyUnbox, FirBlueprint.Targets.UnifiedFragment.UnboxFrame.Entry.finite") (autoDeps := false)
For each scalar reader the generated module has no initializers
and its sole runtime import is the selected unbox. The uniform
finite-runtime condition holds for every external implementation.
:::
:::proof "reader-finite-runtime" (uses := "typed-unbox-compiler")
The law ranges over validated residual states. A saturated closure
call with a nonempty argument list to a unary declaration has no
captures to increment. An ordinary increment would require a
runtime import absent from this module.
:::


:::theorem "reader-address-safety" (parent := "execution") (uses := "typed-unbox-program, address-space") (lean := "FirBlueprint.Targets.UnifiedFragment.UnboxFrame.Entry.directFree, FirBlueprint.Targets.UnifiedFragment.UnboxFrame.Entry.addressSafe") (autoDeps := false)
With all external calls rejected, each generated reader satisfies
the uniform address-space assumption even at zero remaining bytes.
:::
:::proof "reader-address-safety" (uses := "reader-finite-runtime")
Invert the adapted code for each supported allocating direct let.
Its runtime call would contradict the only available import.
Pure external success is impossible and the remaining admissions
require zero bytes.
:::


:::theorem "reader-entry-frame" (parent := "execution") (uses := "supported-function-package, concrete-runtime-relation, external_request_protocol, lcnf-entry-condition") (lean := "FirBlueprint.Targets.UnifiedFragment.UnboxFrame.Entry.rejects, FirBlueprint.Targets.UnifiedFragment.UnboxFrame.Entry.ownershipFrame, FirBlueprint.Targets.UnifiedFragment.UnboxFrame.Entry.rootFrame") (autoDeps := false)
Rejecting all external calls implements any specification of successful
responses. For a generated row with represented parameters and a
validated cache layout, the initial store supplies the full entry
frame with empty reuse facts and zero unused bytes.
:::
:::proof "reader-entry-frame" (uses := "entry-frame-bundle")
Recover locals and arity from the generated row, combine them with
the initial runtime and closure tables, and discharge all successful
external clauses by contradiction. Install the initial cache and ABI facts.
:::


:::theorem "admission-closure-refuted" (parent := "execution") (uses := "typed-unbox-program, external_request_protocol, finite-runtime, admission-interface") (lean := "FirBlueprint.Targets.UnifiedFragment.UnboxFrame.Entry.seven, FirBlueprint.Targets.UnifiedFragment.UnboxFrame.Entry.noAdmission, FirBlueprint.Targets.UnifiedFragment.UnboxFrame.Entry.counterexample") (autoDeps := false)
For every external specification the generated UInt32 reader validates,
adapts and resolves, and meets the external and finite-runtime
conditions. Uniform compiler current-step admission is false.
:::
:::proof "admission-closure-refuted" (uses := "typed-unbox-compiler, reader-entry-frame, reader-finite-runtime, unbox-admission-exclusion")
Enter with tagged seven represented by i32 word 15. Construct the
validated code root. The source takes a step binding UInt32 seven,
so the uniform law would have to admit the unbox at some cost.
The structured rule excludes every cost.
:::


:::theorem "reader-box-entry" (parent := "execution") (uses := "typed-unbox-program, supported-export-package, lcnf-entry-condition, executable_evaluation") (lean := "FirBlueprint.Targets.UnifiedFragment.UnboxFrame.Entry.scalarEntry, FirBlueprint.Targets.UnifiedFragment.UnboxFrame.Entry.selectedKind, FirBlueprint.Targets.UnifiedFragment.UnboxFrame.Entry.heapRead") (autoDeps := false)
A concrete box step on any scalar supplies a full entry for the
generated row and matching export. A heap-only scalar is read back
by the source body even when its kind differs from the declared result.
:::
:::proof "reader-box-entry" (uses := "reader-entry-frame, reader-finite-runtime, typed-unbox-roundtrip, run_done_soundness")
Spend the box budget in the initial store and transport the runtime,
closure, cache and ownership facts to the resulting entry. Read the
result kind from the sole declaration. Run the body with fuel three.
:::


:::theorem "successful-export-refuted" (parent := "execution") (uses := "successful-export-property, typed-unbox-program") (lean := "FirBlueprint.Targets.UnifiedFragment.UnboxFrame.Entry.notSuccessful, FirBlueprint.Targets.UnifiedFragment.UnboxFrame.Entry.refutation") (autoDeps := false)
For each scalar kind there exists a compiled supported export of that
result kind for which `P_success` fails with rejecting externals,
for every choice of the external specification.
:::
:::proof "successful-export-refuted" (uses := "typed-unbox-compiler, reader-finite-runtime, reader-address-safety, reader-box-entry, typed-unbox-export")
Use a live UInt64 box containing seven, or a USize box for the UInt64
reader. Apply the claimed result at its own fuel threshold. The
physical relation would force the export ABI to equal that of the
stored scalar. Distinct scalar kinds have distinct ABIs even when
their Wasm lanes coincide.
:::


:::theorem "reader-criterion" (parent := "execution") (uses := "successful-export-property, typed-unbox-program, typed-unbox-frame, lcnf-entry-condition, concrete-export-termination, return-post") (lean := "FirBlueprint.Targets.UnifiedFragment.UnboxFrame.Entry.body_iff, FirBlueprint.Targets.UnifiedFragment.UnboxFrame.Entry.successfulEntry_iff, FirBlueprint.Targets.UnifiedFragment.UnboxFrame.Entry.success_iff") (autoDeps := false)
For any related entry and any external implementation, the exact
body-level return guarantee holds if and only if a successful read of
the input has the declared kind. With rejecting externals and aligned
cache names, `P_success` is equivalent to that condition at every
related entry. Failed reads impose no obligation.
:::
:::proof "reader-criterion" (uses := "source-run-completeness, typed-unbox-compiler, typed-unbox-spine, typed-unbox-export, reader-box-entry, reader-finite-runtime, reader-address-safety, reader-entry-frame")
Invert body evaluation into lookup and unbox, using any sufficiently
large fuel. In the forward construction apply the typed simulation
to the given locals and recover the declared ABI from the physical
result. Conversely every successful read gives a returned observation,
whose required physical representation forces its kind.
:::


## Paying for a sequence of boxes

A budget can be sufficient for the actual invocation even when the
{bpref "address-space"}[uniform law] fails. The difference already
appears in a unary function that boxes its argument and returns.

:::theorem "address-space-zero" (parent := "execution") (uses := "address-space, admission-interface") (lean := "FirBlueprint.Targets.AddressSpace.weaken, FirBlueprint.Targets.AddressSpace.cost_eq_zero, FirBlueprint.Targets.AddressSpace.safety_iff, FirBlueprint.Targets.AddressSpace.impossible_at_entry") (autoDeps := false)
The uniform address-space assumption forces every admitted advancing
ordinary code step in the core relation to have zero recorded cost.
It suffices to check this at zero budget. A single validated entry
with a positive admitted charge disproves the assumption.
:::
:::proof "address-space-zero" (uses := "entry-frame-bundle")
Reduce the active frame's budget without changing its heap, focus,
machines or suspended callers. Transport and ABI facts are independent
of the numeric index. The same step and admission still apply at zero,
so the charge is at most zero. Conversely a zero charge fits any budget.
:::


:::definition "box-writer" (parent := "contracts") (uses := "lcnf_phase_program, abi-kinds-and-carriers") (lean := "FirBlueprint.Targets.AddressSpace.Writer.name, FirBlueprint.Targets.AddressSpace.Writer.input, FirBlueprint.Targets.AddressSpace.Writer.operand, FirBlueprint.Targets.AddressSpace.Writer.binder, FirBlueprint.Targets.AddressSpace.Writer.body, FirBlueprint.Targets.AddressSpace.Writer.declaration, FirBlueprint.Targets.AddressSpace.Writer.program, FirBlueprint.Targets.AddressSpace.Writer.result, FirBlueprint.Targets.AddressSpace.Writer.env") (autoDeps := false)
The writer takes a scalar, boxes it, and returns the new binding.
Its effective result ABI is tagged for UInt8, a heap object for the
two floating types, and representation-polymorphic for the other kinds.
:::


:::theorem "box-writer-compiler" (parent := "execution") (uses := "box-writer, supported-export-package, generated-declaration-row") (lean := "FirBlueprint.Targets.AddressSpace.Writer.compiler, FirBlueprint.Targets.AddressSpace.Writer.sources, FirBlueprint.Targets.AddressSpace.Writer.selected, FirBlueprint.Targets.AddressSpace.Writer.rowExists, FirBlueprint.Targets.AddressSpace.Writer.cacheEmpty") (autoDeps := false)
All seven writers pass the pipeline. Their generated rows supply
the exact parameter and destination local kinds for boxing. The
initializer table is empty.
:::
:::proof "box-writer-compiler" (uses := "supported-function-package")
Check lowering, validation, adaptation and resolution. Recover
the row and its compiler equations, including local refinement.
:::


:::theorem "box-writer-vacuity" (parent := "execution") (uses := "box-writer, address-space, lcnf-entry-condition, admission-interface") (lean := "FirBlueprint.Targets.AddressSpace.Writer.entry, FirBlueprint.Targets.AddressSpace.Writer.advances, FirBlueprint.Targets.AddressSpace.Writer.admitted, FirBlueprint.Targets.AddressSpace.Writer.vacuity") (autoDeps := false)
For every scalar the generated writer has a related entry with
40 available bytes. Its first let advances and has an admission
charging 40. The uniform address-space law is false. Consequently
an implication that assumes this law, such as `P_success`, gives
no execution evidence for these writers with rejecting externals.
:::
:::proof "box-writer-vacuity" (uses := "box-writer-compiler, reader-entry-frame, address-space-zero, typed-unbox-roundtrip")
Represent the scalar by its physical lane. Build the cache and ABI
frame from the generated row and supply 40 bytes. Invert the compiled
local bindings to obtain direct admission and apply the zero-cost theorem.
:::


:::definition "box-local-prices" (parent := "contracts") (uses := "typed-unbox-roundtrip, concrete-state-relation") (lean := "FirBlueprint.Targets.AddressSpace.Bound, FirBlueprint.Targets.AddressSpace.charge, FirBlueprint.Targets.AddressSpace.Covers, FirBlueprint.Targets.AddressSpace.BoxFrame, FirBlueprint.Targets.AddressSpace.prices, FirBlueprint.Targets.AddressSpace.total, FirBlueprint.Targets.AddressSpace.Boxes, FirBlueprint.Targets.AddressSpace.Spine, FirBlueprint.Targets.AddressSpace.returnsObject") (autoDeps := false)
Assign a byte bound to each scalar variable. At entry read its value
to price immediate boxes at zero and other boxes at 40. Sum charges
over a straight-line sequence of supported boxes ending in a return.
Track whether the returned variable was bound by a box.
:::


:::theorem "box-local-law" (parent := "execution") (uses := "box-local-prices, supported-export-package") (lean := "FirBlueprint.Targets.AddressSpace.Covers.bindBox, FirBlueprint.Targets.AddressSpace.allocate, FirBlueprint.Targets.AddressSpace.simulate, FirBlueprint.Targets.AddressSpace.runtimeLaw, FirBlueprint.Targets.AddressSpace.prices_exact, FirBlueprint.Targets.AddressSpace.covered") (autoDeps := false)
The prices read from the initial environment cover every scalar
operand. Coverage survives binding a box. The production cost-indexed
direct-let simulation then preserves coverage and the unspent budget.
:::
:::proof "box-local-law" (uses := "typed-unbox-roundtrip")
A box result cannot itself be a scalar operand. Every other
lookup is unchanged. Read the actual scalar using the physical
relation and pay for its representation, preserving the remaining
bytes. Apply the compiled boxing step and source determinism.
:::


:::theorem "box-spine-recovery" (parent := "execution") (uses := "box-local-prices, executable_evaluation") (lean := "FirBlueprint.Targets.AddressSpace.recover, FirBlueprint.Targets.AddressSpace.objectOfBox, FirBlueprint.Targets.AddressSpace.resultType") (autoDeps := false)
A successful source evaluation determines a charged derivation at
the sum of the assigned prices. A return of a variable written by
a box has object shape, even in the presence of shadowing.
:::
:::proof "box-spine-recovery" (uses := "source-run-completeness, run_done_soundness")
Invert lookup and boxing at the first step of a sufficiently long
run. Recurse on the residual run. Track the object-valued variables
through each binding and use the final lookup.
:::


:::theorem "box-local-preservation" (parent := "execution") (uses := "box-local-prices, supported-export-package, lcnf-entry-condition, return-post, concrete-export-termination") (lean := "FirBlueprint.Targets.AddressSpace.ofSpine, FirBlueprint.Targets.AddressSpace.preservation, FirBlueprint.Targets.AddressSpace.atEntry") (autoDeps := false)
For a supported export returning a boxed variable at the polymorphic
object ABI, its ordinary source return and a related entry with enough
bytes for the entry prices imply the exact successful export conclusion.
The proof also works with just related aligned locals, an arity check,
a local budget and any caller tail.
:::
:::proof "box-local-preservation" (uses := "box-local-law, box-spine-recovery")
Recover the charged execution and its result shape. Apply the
cost-indexed simulation, use the semantic shape to recover the
declared ABI, and run the actual export at every sufficient fuel.
:::


## When the writer exhausts memory

The entry price predicts the outcome in both directions. Here a trap
means that the target allocator reaches the wasm32 address limit during
a successful FIR computation. The {bpref "fault-post"}[source-fault
contract] concerns a different case.

:::definition "concrete-export-trap" (parent := "contracts") (uses := "concrete-export-termination") (lean := "FirTalos.Concrete.ConcreteTrapsWith, FirTalos.Concrete.ConcreteExportTrapsWith") (autoDeps := false)
Select the function by export name. At every sufficiently large
fuel the Wasm run traps, retaining the final store and trap message
for a specified postcondition.
:::


:::theorem "export-outcomes-disjoint" (parent := "execution") (uses := "concrete-export-trap, concrete-export-termination") (lean := "FirTalos.Concrete.ConcreteExportTerminatesWith.not_trapsWith") (autoDeps := false)
For one invocation a terminating export and a trapping export
are mutually exclusive, whatever their postconditions.
:::
:::proof "export-outcomes-disjoint"
The export lookup fixes the index. Run at the larger of the two fuel
thresholds and compare the two different result constructors.
:::


:::definition "box-cursor-outcome" (parent := "contracts") (uses := "box-local-prices, concrete-export-trap, concrete-export-termination, return-post") (lean := "FirBlueprint.Targets.AddressSpace.Tight, FirBlueprint.Targets.AddressSpace.limit, FirBlueprint.Targets.AddressSpace.outOfSpace, FirBlueprint.Targets.AddressSpace.exhaustedPost, FirBlueprint.Targets.AddressSpace.OutcomeAt") (autoDeps := false)
Exact prices agree with each live scalar binding. A successful export
advances the heap cursor by the sum of these charges. An unpaid call
traps after all complete 40-byte blocks have been consumed. The
structured failure records the next requested end address.
:::


:::theorem "box-allocation-boundary" (parent := "execution") (uses := "box-cursor-outcome, typed-unbox-roundtrip") (lean := "FirBlueprint.Targets.AddressSpace.Writer.cursor, FirBlueprint.Targets.AddressSpace.Writer.exhausted, FirBlueprint.Targets.AddressSpace.limit_step") (autoDeps := false)
A successful concrete scalar box advances the aligned cursor by its
price. If the cursor is valid but the price does not fit, the allocator
reports address-space exhaustion at the cursor plus 40. The last
reachable block boundary is invariant under successful boxes.
:::
:::proof "box-allocation-boundary" (uses := "typed-unbox-roundtrip")
Split immediate, promoted and ordinary heap representations. Invert
the allocation and payload write for both allocated cases. In the
failing branch the requested end already exceeds the address limit.
:::


:::theorem "box-exhaustion" (parent := "execution") (uses := "box-cursor-outcome, box-local-prices, supported-export-package") (lean := "FirBlueprint.Targets.AddressSpace.Tight.bindObject, FirBlueprint.Targets.AddressSpace.firstTrap, FirBlueprint.Targets.AddressSpace.trapWP, FirBlueprint.Targets.AddressSpace.paidWP") (autoDeps := false)
For a charged sequence the successful path spends exactly the
recorded bytes. The failing path traps at its first unpaid host call,
even with a nonempty continuation.
:::
:::proof "box-exhaustion" (uses := "box-allocation-boundary, box-local-law, box-spine-recovery")
At a paid step read the concrete allocation from the simulation
and transport the exact prices and cursor equation. At an unpaid
step recover the compiled local load, apply the box import's trap
contract and discharge the remaining Wasm continuation.
:::


:::theorem "box-exact-outcome" (parent := "execution") (uses := "box-cursor-outcome, box-local-prices, supported-export-package, executable_evaluation") (lean := "FirBlueprint.Targets.AddressSpace.exactOutcome, FirBlueprint.Targets.AddressSpace.boundary") (autoDeps := false)
From a successful FIR evaluation of a sequence returning a boxed
variable at the polymorphic object ABI, the entry charge fits if and
only if the refined export returns with the predicted cursor. Failure
to fit is equivalent to the predicted trap. Only a valid starting
cursor, aligned related locals and the parameter count are needed.
:::
:::proof "box-exact-outcome" (uses := "box-exhaustion, export-outcomes-disjoint, box-spine-recovery")
Recover the execution and the object shape from source evaluation.
Lift the two body proofs through the adapter suffix. Disjointness
supplies both converse implications.
:::


:::theorem "box-writer-source" (parent := "execution") (uses := "box-writer, box-local-prices, source-fuel-runner") (lean := "FirBlueprint.Targets.AddressSpace.Writer.cost, FirBlueprint.Targets.AddressSpace.Writer.named, FirBlueprint.Targets.AddressSpace.Writer.atKind") (autoDeps := false)
The unary writer costs its input price. Its named source call returns
the boxed result at fuel four and the value inhabits the effective
ABI, including the narrower tagged and heap cases.
:::
:::proof "box-writer-source" (uses := "typed-unbox-roundtrip, box-local-law")
Compute the lookup and source boxing step. For UInt8, the payload
fits the tagged bound. Floating inputs always yield heap objects.
:::

:::theorem "box-writer-outcome" (parent := "execution") (uses := "box-cursor-outcome, box-writer, supported-export-package") (lean := "FirBlueprint.Targets.AddressSpace.Writer.writerOutcome") (autoDeps := false)
The same two equivalences hold for the generated unary writer at
every scalar kind, including the narrower tagged and heap result ABIs.
:::
:::proof "box-writer-outcome" (uses := "box-writer-compiler, box-exact-outcome, box-writer-source")
Use the actual generated row, the source boxing equation, the
entry price of the operand and the selected ABI for the boxed value.
:::


:::theorem "box-reader-pair" (parent := "execution") (uses := "box-writer, typed-unbox-program, concrete-runtime-relation, concrete-export-termination, return-post") (lean := "FirBlueprint.Targets.AddressSpace.Writer.runWriter, FirBlueprint.Targets.AddressSpace.Writer.pair") (autoDeps := false)
For each scalar kind, two fixed generated exports round-trip every
bit pattern from any related runtime and clear store with the local
box budget. Both named FIR calls run with fuel four each. The Wasm
reader consumes the writer's actual output stack and store and
restores the input lane and caller tail.
:::
:::proof "box-reader-pair" (uses := "box-writer-compiler, box-writer-outcome, box-writer-source, typed-unbox-export, typed-unbox-roundtrip")
Recover the writer's refined ABI, including the tagged UInt8 and
heap floating cases. Its result widens to the reader's object input.
Use the known box contents for compatibility and the physical return
relation to recover the exact bits. The two modules run in sequence
with their own host environments.
:::


## Repeated calls and the cost of promotion

:::definition "box-batch" (parent := "contracts") (uses := "box-writer, typed-unbox-roundtrip") (lean := "FirBlueprint.Targets.AddressSpace.Writer.costOf, FirBlueprint.Targets.AddressSpace.Writer.stateAfter, FirBlueprint.Targets.AddressSpace.Writer.Batch, FirBlueprint.Targets.AddressSpace.Writer.promoted") (autoDeps := false)
A batch consists of successful raw Wasm runs on a list of scalars.
The caller consumes each result and uses the resulting store for the
next call. Calls may have different fuels. Compute the sum of the
box prices and fold source boxing over the same list. For UInt32
the promotion test is whether the payload exceeds 2147483647.
:::


:::theorem "box-batch-criterion" (parent := "execution") (uses := "box-batch, box-cursor-outcome, concrete-runtime-relation") (lean := "FirBlueprint.Targets.AddressSpace.Writer.singleReturn, FirBlueprint.Targets.AddressSpace.Writer.batchResult, FirBlueprint.Targets.AddressSpace.Writer.batchExists, FirBlueprint.Targets.AddressSpace.Writer.compiledBatch") (autoDeps := false)
Compile a writer once per kind. For any list of matching scalars,
a batch from the initial store exists exactly when the charges plus
1024 reserved bytes fit the address space. Every successful batch
has the predicted cursor, clear failure channel and related final
runtime. The next call has the same exact outcome criterion.
:::
:::proof "box-batch-criterion" (uses := "box-writer-outcome")
Lift each observed success to common fuel with the export theorem.
A trap contradicts that success. Induct on the successful runs to
recover the charge and relation, and on the inputs to build runs
when the total fits.
:::


:::theorem "uint32-promotion-pressure" (parent := "execution") (uses := "box-batch, concrete-export-trap, concrete-export-termination, return-post") (lean := "FirBlueprint.Targets.AddressSpace.Writer.uint32Cost, FirBlueprint.Targets.AddressSpace.Writer.uint32Box, FirBlueprint.Targets.AddressSpace.Writer.uint32Batch, FirBlueprint.Targets.AddressSpace.Writer.pressure") (autoDeps := false)
FIR boxes every UInt32 as a tag and leaves its runtime unchanged.
The generated writer accepts a batch exactly up to 107374156 promoted
values, with any number of immediate values. At that limit the cursor
is 4294967264. Another immediate succeeds without moving it. A larger
payload traps, while the named source call still returns in four fuel
units. These bounds describe the model's address space.
:::
:::proof "uint32-promotion-pressure" (uses := "box-batch-criterion, box-writer-source")
Only promoted tags consume 40 bytes. At the maximum count 32
bytes remain. Apply the next-call criterion and specialize the
source and physical input equations for UInt32.
:::


## Discharging the guards by inspection

:::definition "unified-static-scan" (parent := "contracts") (uses := "unified-program") (lean := "FirBlueprint.Targets.UnifiedFragment.Static.checkValue, FirBlueprint.Targets.UnifiedFragment.Static.checkBody, FirBlueprint.Targets.UnifiedFragment.Static.check") (autoDeps := false)
Scan all code declarations, including join bodies and case arms.
The scan permits returns, jumps, cases, join declarations, lets,
decrements and unreachable code. It rejects unbox and named calls
to Array push or retained read. Compiler admission is a separate check.
:::

:::theorem "unified-static-guards" (parent := "execution") (uses := "unified-static-scan, unified-run-guards, unified-program-meter, source-fuel-runner") (lean := "FirBlueprint.Targets.UnifiedFragment.Static.origin_checked, FirBlueprint.Targets.UnifiedFragment.Static.guards, FirBlueprint.Targets.UnifiedFragment.Static.measured_iff") (autoDeps := false)
A passing program satisfies all four guards for every entry,
argument array and initial runtime. For an admitted entry, any raw
return is a measured return at the same fuel for some charge.
:::
:::proof "unified-static-guards" (uses := "unified-origin-reachable, unified-prefix-guard")
Induct on the origin of the current code to recover the scan of the
block at hand. Its first instruction satisfies the guard. Apply the
prefix characterization at the completing fuel.
:::

:::definition "unified-raw-export" (parent := "contracts") (uses := "unified-program, unified-measured-return, unified-invocation-safety, concrete-runtime-relation, concrete-export-termination, return-post") (lean := "FirBlueprint.Targets.UnifiedFragment.Static.RawExport") (autoDeps := false)
Fix one compiled export. Each saturated source return determines
a full runtime, a sharp fuel threshold and a least allocation
reserve. Any related store with that reserve and represented
arguments realizes the same return relation.
:::

:::theorem "unified-static-export" (parent := "execution") (uses := "unified-static-scan, unified-raw-export, unified-program") (lean := "FirBlueprint.Targets.UnifiedFragment.Static.rawExport") (autoDeps := false)
For a checked positive-arity entry with the specified ABI, a passing
scan suffices for preservation from a raw return.
:::
:::proof "unified-static-export" (uses := "unified-static-guards, unified-guard-recovery, unified-measured-transfer, unified-measured-reserve, source-run-fuel-threshold, unified-named-execution")
Arity gives a parameter binding. Recover the charged derivation
using the static guards. Count the actual path to the terminal
inspection and transfer its threshold to the meter. Instantiate
the named export theorem at the recovered cost.
:::

:::definition "known-box-test" (parent := "contracts") (uses := "source-runtime-model") (lean := "FirBlueprint.Targets.UnifiedFragment.KnownBox.KnownRoundTrip, FirBlueprint.Targets.UnifiedFragment.KnownBox.sourceBody, FirBlueprint.Targets.UnifiedFragment.KnownBox.programFromBody, FirBlueprint.Targets.UnifiedFragment.KnownBox.sameType, FirBlueprint.Targets.UnifiedFragment.KnownBox.checkBody") (autoDeps := false)
Check a single-entry body that binds a 64-bit literal, boxes it,
unboxes the resulting object as a 64-bit scalar and returns that
scalar. Each operand must refer to the preceding result. Names of
binders and the choice of variable identifiers are immaterial.
:::

:::theorem "known-box-guards" (parent := "execution") (uses := "known-box-test, unified-invocation-safety") (lean := "FirBlueprint.Targets.UnifiedFragment.KnownBox.checkBody_guards, FirBlueprint.Targets.UnifiedFragment.KnownBox.guards, FirBlueprint.Targets.UnifiedFragment.KnownBox.checkBody_accepts, FirBlueprint.Targets.UnifiedFragment.KnownBox.checkBody_accepts_alpha, FirBlueprint.Targets.UnifiedFragment.KnownBox.alphaRoundTrip_guards, FirBlueprint.Targets.UnifiedFragment.KnownBox.unbox_check_rejects_mismatched, FirBlueprint.Targets.UnifiedFragment.KnownBox.unbox_check_rejects_wrong_kind, FirBlueprint.Targets.UnifiedFragment.KnownBox.parameter_unbox_rejected, FirBlueprint.Targets.UnifiedFragment.KnownBox.roundTrip_extends_static") (autoDeps := false)
Every accepted body satisfies the local guards in its single-entry
program for any initial runtime and any value of the unused parameter.
The test accepts renamed instances that the general static scan
excludes. It rejects a mismatched result type, the wrong scalar kind and
an unbox of the object parameter itself.
:::
:::proof "known-box-guards" (uses := "unified-unbox-domain")
Recover the literal and the three declarations from the successful
check. Follow the source states through the fresh allocation. The
unbox reads that cell, whose contents determine the scalar kind.
This guard argument is independent of compiler acceptance.
:::

:::definition "known-box-parameter" (parent := "contracts") (uses := "known-box-test") (lean := "FirBlueprint.Targets.UnifiedFragment.KnownBoxParam.KnownParameterRoundTrip, FirBlueprint.Targets.UnifiedFragment.KnownBoxParam.sourceBody, FirBlueprint.Targets.UnifiedFragment.KnownBoxParam.programFromBody, FirBlueprint.Targets.UnifiedFragment.KnownBoxParam.representedScalar, FirBlueprint.Targets.UnifiedFragment.KnownBoxParam.checkParameterBody") (autoDeps := false)
Accept a body that boxes its unsigned 64-bit parameter, unboxes
the result at the same width, and returns it. Check the type of the
parameter and the variable used by each instruction.
:::

:::theorem "known-box-parameter-guards" (parent := "execution") (uses := "known-box-parameter, unified-invocation-safety") (lean := "FirBlueprint.Targets.UnifiedFragment.KnownBoxParam.checkParameterBody_guards, FirBlueprint.Targets.UnifiedFragment.KnownBoxParam.guards, FirBlueprint.Targets.UnifiedFragment.KnownBoxParam.checkParameterBody_accepts, FirBlueprint.Targets.UnifiedFragment.KnownBoxParam.parameterRoundTrip_guards, FirBlueprint.Targets.UnifiedFragment.KnownBoxParam.checkParameterBody_rejects_wrong_kind, FirBlueprint.Targets.UnifiedFragment.KnownBoxParam.parameterRoundTrip_extends_static") (autoDeps := false)
For every accepted body, providing a 64-bit scalar at entry suffices
for the guards throughout the run. The checker accepts the example
excluded by the general static scan and rejects its 32-bit variant
with a 64-bit unbox.
:::
:::proof "known-box-parameter-guards" (uses := "unified-unbox-domain")
Track the parameter through the initial binding and allocation.
Reading the newly bound box recovers that scalar even if an earlier
binding used the same identifier.
:::

:::definition "known-box-parameter-instance" (parent := "contracts") (uses := "known-box-parameter") (lean := "FirBlueprint.Targets.UnifiedFragment.KnownBoxParamCompiled.spec, FirBlueprint.Targets.UnifiedFragment.KnownBoxParamCompiled.program, FirBlueprint.Targets.UnifiedFragment.KnownBoxParamCompiled.sourceDecl, FirBlueprint.Targets.UnifiedFragment.KnownBoxParamCompiled.sourceEnv") (autoDeps := false)
Use a single unsigned 64-bit parameter and result, with a temporary
heap box between them.
:::

:::theorem "known-box-parameter-run" (parent := "execution") (uses := "known-box-parameter-instance, unified-program, unified-execution-budget") (tags := "program-instance, retire-after-return") (lean := "FirBlueprint.Targets.UnifiedFragment.KnownBoxParamCompiled.admitted, FirBlueprint.Targets.UnifiedFragment.KnownBoxParamCompiled.sourceBudget, FirBlueprint.Targets.UnifiedFragment.KnownBoxParamCompiled.compiledRunner") (autoDeps := false)
For every 64-bit word the source charges one box allocation and the
compiled export returns the original i64 word from a fresh store.
The final store represents the source runtime and reports no failure.
:::
:::proof "known-box-parameter-run" (uses := "unified-named-execution, known-box-parameter-guards")
Construct the operand relation from the actual scalar input. The box
stores this scalar in a new live cell, which justifies unboxing at the
declared width. Apply named execution with the resulting charge.
:::

### Following values through a block

:::definition "scalar-flow-facts" (parent := "contracts") (uses := "source-runtime-model, unified-static-scan, known-box-test") (lean := "FirBlueprint.Targets.UnifiedFragment.ScalarFlow.Fact, FirBlueprint.Targets.UnifiedFragment.ScalarFlow.BoxAt, FirBlueprint.Targets.UnifiedFragment.ScalarFlow.Holds, FirBlueprint.Targets.UnifiedFragment.ScalarFlow.literalFact, FirBlueprint.Targets.UnifiedFragment.ScalarFlow.boxFact, FirBlueprint.Targets.UnifiedFragment.ScalarFlow.unboxOK, FirBlueprint.Targets.UnifiedFragment.ScalarFlow.checkLet, FirBlueprint.Targets.UnifiedFragment.ScalarFlow.afterLet, FirBlueprint.Targets.UnifiedFragment.ScalarFlow.Continues") (autoDeps := false)
Track one bound scalar or its box. A heap box must contain a live scalar
of the recorded kind with reference count at most the recorded limit.
A tagged box needs no count. An unbox requires the recorded variable
and matching result type. Untracked bindings discard the fact.
:::

:::theorem "scalar-flow-local" (parent := "execution") (uses := "scalar-flow-facts, unified-run-guards") (lean := "FirBlueprint.Targets.UnifiedFragment.ScalarFlow.BoxAt.compatible, FirBlueprint.Targets.UnifiedFragment.ScalarFlow.BoxAt.bounded, FirBlueprint.Targets.UnifiedFragment.ScalarFlow.BoxAt.of_box, FirBlueprint.Targets.UnifiedFragment.ScalarFlow.BoxAt.weaken, FirBlueprint.Targets.UnifiedFragment.ScalarFlow.BoxAt.increase, FirBlueprint.Targets.UnifiedFragment.ScalarFlow.letGuard, FirBlueprint.Targets.UnifiedFragment.ScalarFlow.binding") (autoDeps := false)
A fresh box has count at most one. Incrementing by an amount raises
the bound by at most that amount. Each accepted binding satisfies the
local guard and supplies its successor fact on success.
:::
:::proof "scalar-flow-local" (uses := "unified-unbox-domain")
Split boxing into its tagged and heap cases. At an increment, inspect
the live cell and its replacement, allowing persistent objects to stay
unchanged. A successful compatible unbox recovers the actual scalar kind.
:::

:::definition "scalar-flow-scan" (parent := "contracts") (uses := "scalar-flow-facts, unified-block-policy") (lean := "FirBlueprint.Targets.UnifiedFragment.ScalarFlow.checkInc, FirBlueprint.Targets.UnifiedFragment.ScalarFlow.afterInc, FirBlueprint.Targets.UnifiedFragment.ScalarFlow.checkBody, FirBlueprint.Targets.UnifiedFragment.ScalarFlow.check, FirBlueprint.Targets.UnifiedFragment.ScalarFlow.Active, FirBlueprint.Targets.UnifiedFragment.ScalarFlow.policy") (autoDeps := false)
Check every declaration, starting without assumptions about its parameters.
Track literal values through boxing, increments and unboxing. Require the
updated count bound to fit in 32 bits. Reset the fact at joins, branches,
decrements and calls.
:::

:::theorem "scalar-flow-safe" (parent := "execution") (uses := "scalar-flow-scan, unified-run-guards, unified-program-meter") (lean := "FirBlueprint.Targets.UnifiedFragment.ScalarFlow.guards, FirBlueprint.Targets.UnifiedFragment.ScalarFlow.measured_iff, FirBlueprint.Targets.UnifiedFragment.ScalarFlow.of_static, FirBlueprint.Targets.UnifiedFragment.ScalarFlow.of_known, FirBlueprint.Targets.UnifiedFragment.ScalarFlow.refuses_wrong_kind, FirBlueprint.Targets.UnifiedFragment.ScalarFlow.refuses_unverified_input") (autoDeps := false)
The scan implies all run guards for arbitrary arguments and starting
runtimes. For an admitted program and a returning observation, raw execution
is equivalent to a measured run for some charge. The scan covers every
previously accepted static program and every adjacent literal round trip.
It rejects a wrong-width unbox and an unverified object parameter.
:::
:::proof "scalar-flow-safe" (uses := "scalar-flow-local, unified-block-preservation, unified-prefix-guard")
Instantiate block preservation with the current fact and the scan of the
remaining code. Lookup identifies the actual operand at each checked step.
Use the count bound for increments and the scalar kind for unboxing.
:::

:::definition "scalar-flow-rebox" (parent := "contracts") (uses := "scalar-flow-scan, known-box-test") (lean := "FirBlueprint.Targets.UnifiedFragment.ScalarFlow.increments, FirBlueprint.Targets.UnifiedFragment.ScalarFlow.twice") (autoDeps := false)
Box an unsigned 64-bit literal, increment its count several times, unbox
and box the result again. The second box has its own increment sequence.
:::

:::theorem "scalar-flow-rebox-bound" (parent := "execution") (uses := "scalar-flow-rebox") (lean := "FirBlueprint.Targets.UnifiedFragment.ScalarFlow.increments_iff, FirBlueprint.Targets.UnifiedFragment.ScalarFlow.twice_iff") (autoDeps := false)
The scan accepts this body exactly when one plus the sum of each
sequence is strictly below $`2^{32}`. The two sums are independent.
:::
:::proof "scalar-flow-rebox-bound"
Induct on the increments with an arbitrary incoming bound. Every prefix
sum is bounded by the total, and the next box starts again at one.
:::

:::definition "scalar-flow-entry" (parent := "contracts") (uses := "scalar-flow-scan, unified-program") (lean := "FirBlueprint.Targets.UnifiedFragment.ScalarFlow.direct, FirBlueprint.Targets.UnifiedFragment.ScalarFlow.straight, FirBlueprint.Targets.UnifiedFragment.ScalarFlow.Seeds, FirBlueprint.Targets.UnifiedFragment.ScalarFlow.addParam, FirBlueprint.Targets.UnifiedFragment.ScalarFlow.seeds, FirBlueprint.Targets.UnifiedFragment.ScalarFlow.checkEntry") (autoDeps := false)
For a straight-line body without calls, start the scan either with
no fact or with a scalar from the physical parameter row. Process
bindings from left to right. A later binding hides every earlier
fact about the same variable, including when its kind is an object.
:::

:::theorem "scalar-flow-entry-safe" (parent := "execution") (uses := "scalar-flow-entry, unified-run-guards, concrete-runtime-relation") (lean := "FirBlueprint.Targets.UnifiedFragment.ScalarFlow.Active.increment, FirBlueprint.Targets.UnifiedFragment.ScalarFlow.Active.guard, FirBlueprint.Targets.UnifiedFragment.ScalarFlow.straight_guards, FirBlueprint.Targets.UnifiedFragment.ScalarFlow.seeds_hold, FirBlueprint.Targets.UnifiedFragment.ScalarFlow.entry_guards, FirBlueprint.Targets.UnifiedFragment.ScalarFlow.of_parameter, FirBlueprint.Targets.UnifiedFragment.ScalarFlow.shadow") (autoDeps := false)
For a saturated entry, represented arguments justify the initial
facts. Passing the scan then implies all guards through return.
The scan accepts every previously checked 64-bit parameter round trip.
Swapping two parameters with the same identifier can change the result.
:::
:::proof "scalar-flow-entry-safe" (uses := "scalar-flow-local, known-box-parameter-guards")
Induct over the physical argument relation in parallel with binding
the source parameters. A direct let can only yield a value. Increments
preserve the fact with its adjusted limit. Decrements clear it.
:::

:::theorem "scalar-flow-entry-export" (parent := "execution") (uses := "scalar-flow-entry, unified-execution-budget, unified-program-meter, unified-invocation-safety") (lean := "FirBlueprint.Targets.UnifiedFragment.ScalarFlow.entry_preservation") (autoDeps := false)
Fix an admitted compiled entry passing the scan. Given related arguments
and a raw source return, recover the least reserve and the refined
compiled return on any corresponding store with that much space.
:::
:::proof "scalar-flow-entry-export" (uses := "scalar-flow-entry-safe, unified-guarded-preservation")
Read the arity from the physical row and construct the binding.
Supply the guards from the entry scan before replaying the source return.
:::

:::theorem "scalar-flow-count-iff" (parent := "execution") (uses := "scalar-flow-entry, increment-sequence, concrete-export-termination") (lean := "FirBlueprint.Targets.UnifiedFragment.ScalarFlow.sequence_iff, FirBlueprint.Targets.UnifiedFragment.ScalarFlow.sequence_export") (autoDeps := false)
For the increment sequence the entry scan is exact. It accepts if
and only if the generated export establishes the refined return for
every 64-bit payload.
:::
:::proof "scalar-flow-count-iff" (uses := "scalar-flow-rebox-bound, increment-sequence-bound")
The scan accepts precisely when the final count fits the header.
Use the compiled sequence boundary for both directions.
:::

### Returning the original scalar

:::definition "scalar-chain" (parent := "contracts") (uses := "scalar-flow-scan, typed-unbox-roundtrip") (lean := "FirBlueprint.Targets.UnifiedFragment.ScalarFlow.Payload, FirBlueprint.Targets.UnifiedFragment.ScalarFlow.Carries, FirBlueprint.Targets.UnifiedFragment.ScalarFlow.chain") (autoDeps := false)
Follow one parameter through boxes, checked increments and matching
unboxes up to a scalar return. The scan records the current binder and
the count bound for the current box. On success it returns the number of
boxes created. The semantic invariant also records the original payload.
:::

:::theorem "scalar-chain-budget" (parent := "execution") (uses := "scalar-chain") (lean := "FirBlueprint.Targets.UnifiedFragment.ScalarFlow.Payload.fresh, FirBlueprint.Targets.UnifiedFragment.ScalarFlow.Payload.inc, FirBlueprint.Targets.UnifiedFragment.ScalarFlow.unknown, FirBlueprint.Targets.UnifiedFragment.ScalarFlow.checked, FirBlueprint.Targets.UnifiedFragment.ScalarFlow.chain_budget") (autoDeps := false)
A successful scan implies the straight-line guard check and constructs
a complete charged return of the original scalar. The charge is the
number of boxes times the cost of boxing that payload. This includes
tagged source values that need a physical allocation.
:::
:::proof "scalar-chain-budget" (uses := "scalar-flow-local, typed-unbox-roundtrip")
Start each box with count one. An increment changes the count in an
ordinary cell and preserves the exact unbox result. The unbox puts that
result in the next binder. The scan rejects any loss of the tracked fact
before the final return.
:::

:::theorem "scalar-chain-run" (parent := "execution") (uses := "scalar-chain, unified-program") (lean := "FirBlueprint.Targets.UnifiedFragment.ScalarFlow.chain_runner") (autoDeps := false)
For an admitted one-parameter entry with matching scalar input and result
ABIs, a successful scan and enough space suffice. The source returns and
the compiled export returns the original physical lane for every
sufficiently large fuel allowance.
:::
:::proof "scalar-chain-run" (uses := "scalar-chain-budget, unified-named-execution, typed-unbox-export")
Bind the represented parameter, then supply the derived execution budget
to the named execution theorem. Scalar representation uniquely determines
the result word.
:::

:::definition "scalar-rebox-example" (parent := "contracts") (uses := "scalar-chain") (lean := "FirBlueprint.Targets.UnifiedFragment.ScalarFlow.Rebox.entry, FirBlueprint.Targets.UnifiedFragment.ScalarFlow.Rebox.param, FirBlueprint.Targets.UnifiedFragment.ScalarFlow.Rebox.pack, FirBlueprint.Targets.UnifiedFragment.ScalarFlow.Rebox.unpack, FirBlueprint.Targets.UnifiedFragment.ScalarFlow.Rebox.body, FirBlueprint.Targets.UnifiedFragment.ScalarFlow.Rebox.declaration, FirBlueprint.Targets.UnifiedFragment.ScalarFlow.Rebox.program") (autoDeps := false)
Increment a first box by 4,294,967,294, unbox it, box the result and
increment the second box by two. Return the final unboxed scalar.
:::

:::theorem "scalar-rebox-run" (parent := "execution") (uses := "scalar-rebox-example") (tags := "program-instance, retire-after-return") (lean := "FirBlueprint.Targets.UnifiedFragment.ScalarFlow.Rebox.two, FirBlueprint.Targets.UnifiedFragment.ScalarFlow.Rebox.admitted, FirBlueprint.Targets.UnifiedFragment.ScalarFlow.Rebox.compiled") (autoDeps := false)
The unified checker admits the program for `UInt8`, `UInt32` and `UInt64`.
Both machines return the original bits on every input of those types.
There is no remaining source return or space hypothesis.
:::
:::proof "scalar-rebox-run" (uses := "scalar-chain-run, typed-unbox-roundtrip")
The scan finds two boxes. Even when both require physical allocation,
the total charge is at most 80 bytes in the fresh store.
:::

### When a fresh box resets the count

An increment near the limit can be harmless in a later round. For
example, adding `2^32 - 2` twice to one ordinary box overflows, while
adding it once to each of two fresh boxes leaves both counts representable.
The two programs also spend different amounts of address space.

:::definition "scalar-rounds" (parent := "contracts") (uses := "scalar-chain, scalar-rebox-example") (lean := "FirBlueprint.Targets.UnifiedFragment.ScalarFlow.Family.entry, FirBlueprint.Targets.UnifiedFragment.ScalarFlow.Family.scalarId, FirBlueprint.Targets.UnifiedFragment.ScalarFlow.Family.boxId, FirBlueprint.Targets.UnifiedFragment.ScalarFlow.Family.param, FirBlueprint.Targets.UnifiedFragment.ScalarFlow.Family.pack, FirBlueprint.Targets.UnifiedFragment.ScalarFlow.Family.unpack, FirBlueprint.Targets.UnifiedFragment.ScalarFlow.Family.body, FirBlueprint.Targets.UnifiedFragment.ScalarFlow.Family.declaration, FirBlueprint.Targets.UnifiedFragment.ScalarFlow.Family.program, FirBlueprint.Targets.UnifiedFragment.ScalarFlow.Family.Allowed, FirBlueprint.Targets.UnifiedFragment.ScalarFlow.Family.Fits") (autoDeps := false)
Each inner list gives the increments between one box and its matching
unbox. The outer list orders the rounds. The final scalar is returned,
including when the list is empty. A round fits when one plus its sum is
strictly below `2^32`.
:::

:::theorem "scalar-rounds-admitted" (parent := "execution") (uses := "scalar-rounds, unified-program") (lean := "FirBlueprint.Targets.UnifiedFragment.ScalarFlow.Family.scan_iff, FirBlueprint.Targets.UnifiedFragment.ScalarFlow.Family.hygienic, FirBlueprint.Targets.UnifiedFragment.ScalarFlow.Family.safety, FirBlueprint.Targets.UnifiedFragment.ScalarFlow.Family.signature, FirBlueprint.Targets.UnifiedFragment.ScalarFlow.Family.admitted") (autoDeps := false)
For `UInt8`, `UInt32` and `UInt64` the compiler accepts every list of
rounds, regardless of the amounts. The syntactic chain scan returns
the number of rounds exactly when every round fits.
:::
:::proof "scalar-rounds-admitted" (uses := "scalar-chain, scalar-flow-local")
Use descending even identifiers for scalars and odd identifiers for
boxes. Induct on the two lists to establish fresh binders, operand
kinds, scope and both closure and reuse checks. The scan starts each
box at one, independent of all earlier counts.
:::

:::definition "scalar-rounds-state" (parent := "contracts") (uses := "scalar-rounds, typed-unbox-roundtrip") (lean := "FirBlueprint.Targets.UnifiedFragment.ScalarFlow.Family.held, FirBlueprint.Targets.UnifiedFragment.ScalarFlow.Family.after, FirBlueprint.Targets.UnifiedFragment.ScalarFlow.Family.steps, FirBlueprint.Targets.UnifiedFragment.ScalarFlow.Family.Tagged, FirBlueprint.Targets.UnifiedFragment.ScalarFlow.Family.Safe") (autoDeps := false)
A tagged source value leaves the runtime alone. Otherwise each round
adds a live cell with count one plus the round sum. Count two lets per
round and one instruction per increment.
:::

:::theorem "scalar-rounds-source" (parent := "execution") (uses := "scalar-rounds-state, source-fuel-runner") (lean := "FirBlueprint.Targets.UnifiedFragment.ScalarFlow.Family.fresh_held, FirBlueprint.Targets.UnifiedFragment.ScalarFlow.Family.inc_held, FirBlueprint.Targets.UnifiedFragment.ScalarFlow.Family.unbox_held, FirBlueprint.Targets.UnifiedFragment.ScalarFlow.Family.source_iff") (autoDeps := false)
For all seven scalar kinds and any initial runtime, the raw source run
returns exactly at or above the instruction count plus three. It returns
the original bits and the computed heap, even after an oversized increment.
:::
:::proof "scalar-rounds-source" (uses := "typed-unbox-roundtrip")
Track the newly inserted cell through each increment, read it back,
and advance the machine to the next round. Entry, return and inspection
of the terminal state account for the three remaining steps.
:::

:::theorem "scalar-rounds-meter" (parent := "execution") (uses := "scalar-rounds-state, unified-execution-budget") (lean := "FirBlueprint.Targets.UnifiedFragment.ScalarFlow.Family.fits_of_guard, FirBlueprint.Targets.UnifiedFragment.ScalarFlow.Family.budget, FirBlueprint.Targets.UnifiedFragment.ScalarFlow.Family.safe_of_related, FirBlueprint.Targets.UnifiedFragment.ScalarFlow.Family.safe_iff, FirBlueprint.Targets.UnifiedFragment.ScalarFlow.Family.guard_iff, FirBlueprint.Targets.UnifiedFragment.ScalarFlow.Family.meter_iff") (autoDeps := false)
For the three admitted kinds the meter requires the same fuel. Only
`UInt64` needs every round to fit. A physical immediate costs zero,
and every other box costs 40 bytes. In particular a large `UInt32`
requires physical space while remaining tagged in the source.
:::
:::proof "scalar-rounds-meter" (uses := "scalar-rounds-source, scalar-rounds-admitted, unified-meter-at-fuel, unified-reuse-closure-live-count")
Inspect the guards along the source prefix. The surviving ordinary
cells also give the same count bounds from any final heap refinement.
Conversely the bounds pay for each operation in the measured run.
:::

:::theorem "scalar-rounds-refinement" (parent := "execution") (uses := "scalar-rounds-state, concrete-runtime-relation") (lean := "FirBlueprint.Targets.UnifiedFragment.ScalarFlow.Family.compiled_iff") (autoDeps := false)
With enough physical space, eventual return of the original bits from
the fresh compiled export with the full runtime relation is equivalent
to the count condition for the chosen kind.
:::
:::proof "scalar-rounds-refinement" (uses := "scalar-rounds-admitted, scalar-rounds-meter, unified-named-execution")
Bind the single represented argument and apply the named execution
theorem. In the reverse direction read the counts in the final heap.
:::

:::definition "scalar-overflow-path" (parent := "contracts") (uses := "unified-execution-budget, increment-import-harness") (lean := "FirBlueprint.Targets.UnifiedFragment.ScalarFlow.Overflow, FirBlueprint.Targets.UnifiedFragment.ScalarFlow.faultPost") (autoDeps := false)
A failing prefix consists of charged lets and safe increments followed
by an increment that overflows a live, nonpersistent heap cell. Record
the attempted count and the runtime just before that instruction.
:::

:::theorem "scalar-overflow-export" (parent := "execution") (uses := "scalar-overflow-path, unified-program") (lean := "FirBlueprint.Targets.UnifiedFragment.ScalarFlow.Overflow.compiled") (autoDeps := false)
For an admitted compiled declaration, represented arguments and a
related initial state with space for the prefix, the selected export
traps at all sufficiently large fuels. The message and failure field
report the attempted count and the physical runtime still represents
the state before the attempt.
:::
:::proof "scalar-overflow-export" (uses := "increment-import-prefix, unified-entry-replay, unified-preservation")
Recover the function, local slots and import indices from compilation.
Propagate successful instructions up to the failing call and use the
live ordinary header there. No property of the unreachable suffix is
needed beyond compiler admission.
:::

:::theorem "scalar-rounds-trap" (parent := "execution") (uses := "scalar-rounds-state, scalar-overflow-path") (lean := "FirBlueprint.Targets.UnifiedFragment.ScalarFlow.Family.before_increments, FirBlueprint.Targets.UnifiedFragment.ScalarFlow.Family.crossing, FirBlueprint.Targets.UnifiedFragment.ScalarFlow.Family.before_round, FirBlueprint.Targets.UnifiedFragment.ScalarFlow.Family.first_overflow, FirBlueprint.Targets.UnifiedFragment.ScalarFlow.Family.trap, FirBlueprint.Targets.UnifiedFragment.ScalarFlow.Family.split_increments, FirBlueprint.Targets.UnifiedFragment.ScalarFlow.Family.split_rounds") (autoDeps := false)
For `UInt64`, split at the first failing round and the first failing
increment in it. The actual compiled export traps on every payload
provided the allocations through that round fit. Later rounds need
no allocation reserve.
:::
:::proof "scalar-rounds-trap" (uses := "scalar-rounds-admitted, scalar-rounds-source, scalar-overflow-export, unified-source-acceptance")
Decompose each failed sum at its first crossing. Charge 40 bytes
for each earlier round and the current box. Execute the paid increments
and stop at the crossing without reading the box again.
:::

:::theorem "scalar-rounds-success" (parent := "execution") (uses := "scalar-rounds") (lean := "FirBlueprint.Targets.UnifiedFragment.ScalarFlow.Family.excludes_success, FirBlueprint.Targets.UnifiedFragment.ScalarFlow.Family.success_iff") (autoDeps := false)
Given enough space for the list of rounds, some Wasm execution succeeds
exactly when the kind is `UInt8` or `UInt32`, or every round fits.
This test places no restriction on the return words or final store.
:::
:::proof "scalar-rounds-success" (uses := "scalar-rounds-refinement, scalar-rounds-trap")
A successful execution would remain successful at a larger fuel that
also exposes the first trap. Determinism excludes that possibility.
:::

:::theorem "increment-sequence-success" (parent := "execution") (uses := "increment-sequence, scalar-overflow-path") (lean := "FirBlueprint.Targets.UnifiedFragment.IncrementSequence.trapped, FirBlueprint.Targets.UnifiedFragment.IncrementSequence.success_iff") (autoDeps := false)
For the program that returns the box itself, the entry scan characterizes
actual Wasm success separately for every `UInt64` payload. On overflow
the production export reports the attempted count and preserves the
last paid runtime, for any suffix.
:::
:::proof "increment-sequence-success" (uses := "increment-sequence-bound, scalar-flow-count-iff, scalar-rounds-trap, scalar-overflow-export, scalar-rounds-success, unified-named-execution")
The prefix up to the crossing is independent of the continuation.
Use it with a return of the box and apply the named execution rule
for the successful case. A single fresh box always fits.
:::

### Which operation fails first?

The arithmetic test checks space before looking at a round's increments.
For example, after 107,374,155 heap boxes only one more box fits. A
count overflow in that last box wins. Move the same increment into
the next round and allocation fails before the count is inspected.

:::definition "scalar-flat-entry" (parent := "contracts") (uses := "scalar-chain, unified-checked-acceptance") (lean := "FirBlueprint.Targets.UnifiedFragment.ScalarFlow.Shallow, FirBlueprint.Targets.UnifiedFragment.ScalarFlow.invoke?") (autoDeps := false)
The entry consists of boxes, unboxes, checked increments and a return.
Compile the program, select its named export and run it with one physical
argument in a fresh store. Keep the entire Wasm outcome.
:::

:::theorem "scalar-flat-depth" (parent := "execution") (uses := "scalar-flat-entry, numeric-depth-test") (lean := "FirBlueprint.Targets.UnifiedFragment.ScalarFlow.Shallow.layout, FirBlueprint.Targets.UnifiedFragment.ScalarFlow.shallow_of_chain, FirBlueprint.Targets.UnifiedFragment.ScalarFlow.Family.shallow, FirBlueprint.Targets.UnifiedFragment.ScalarFlow.Shallow.depth, FirBlueprint.Targets.UnifiedFragment.ScalarFlow.invoke_eq, FirBlueprint.Targets.UnifiedFragment.ScalarFlow.Shallow.gas, FirBlueprint.Targets.UnifiedFragment.ScalarFlow.Shallow.at_positive") (autoDeps := false)
Every scanned chain and every generated list of rounds has depth one,
including lists that overflow. Zero gas yields fuel exhaustion and all
positive gas settings give the same result.
:::
:::proof "scalar-flat-depth" (uses := "numeric-depth, unified-source-acceptance, unified-entry-replay")
Invert the adapted lets and increments to identify the local reads and
writes. Resolve every call as an import. The return and optional
unreachable instruction also pass the single-depth test.
:::

:::theorem "scalar-flat-execution" (parent := "execution") (uses := "scalar-flat-entry, scalar-rounds-state") (lean := "FirBlueprint.Targets.UnifiedFragment.ScalarFlow.chain_invoke, FirBlueprint.Targets.UnifiedFragment.ScalarFlow.Family.at_zero, FirBlueprint.Targets.UnifiedFragment.ScalarFlow.Family.returned, FirBlueprint.Targets.UnifiedFragment.ScalarFlow.Family.trapped") (autoDeps := false)
One unit of gas suffices for any admitted matching scalar entry accepted
by the scan if its allocations fit. For the generated family it also
suffices to expose a count trap when the prefix fits.
:::
:::proof "scalar-flat-execution" (uses := "scalar-flat-depth, scalar-chain-run, scalar-rounds-refinement, scalar-rounds-trap")
Use the result at a positive depth above the simulation threshold.
Changing this depth to any positive number preserves the full outcome.
:::

:::definition "scalar-price-path" (parent := "contracts") (uses := "scalar-rounds, box-cursor-outcome") (lean := "FirBlueprint.Targets.UnifiedFragment.ScalarFlow.Family.Unary, FirBlueprint.Targets.UnifiedFragment.ScalarFlow.Family.Price, FirBlueprint.Targets.UnifiedFragment.ScalarFlow.Family.RoundPath, FirBlueprint.Targets.UnifiedFragment.ScalarFlow.Family.spacePost, FirBlueprint.Targets.UnifiedFragment.ScalarFlow.Family.resultPost") (autoDeps := false)
A unary import reads a local and calls the resolved host operation.
A path tracks the cursor up to a return or an unpaid box, recording
the last runtime. The space fault names the requested end address.
:::

:::theorem "scalar-price-cursor" (parent := "execution") (uses := "scalar-price-path, concrete-runtime-relation") (lean := "FirBlueprint.Targets.UnifiedFragment.ScalarFlow.Family.Unary.cursor, FirBlueprint.Targets.UnifiedFragment.ScalarFlow.Family.Unary.traps, FirBlueprint.Targets.UnifiedFragment.ScalarFlow.Family.pack_import, FirBlueprint.Targets.UnifiedFragment.ScalarFlow.Family.unpack_import, FirBlueprint.Targets.UnifiedFragment.ScalarFlow.Family.box_cursor, FirBlueprint.Targets.UnifiedFragment.ScalarFlow.Family.unbox_cursor, FirBlueprint.Targets.UnifiedFragment.ScalarFlow.Family.Price.cursor") (autoDeps := false)
A successful compiled box advances the cursor by exactly its physical
charge. An unbox leaves it fixed. A failed host call transfers its
trap directly through the code for the let.
:::
:::proof "scalar-price-cursor" (uses := "box-allocation-boundary, typed-unbox-export, unified-preservation")
Identify the argument slot and import from lowering. Compare two
postconditions at a common execution fuel, one fixing the next store
and the other giving its cursor. This recovers the exact movement
from the simulation that only promised a remaining budget.
:::

:::theorem "scalar-first-unpaid" (parent := "execution") (uses := "scalar-price-path, scalar-rounds-state") (lean := "FirBlueprint.Targets.UnifiedFragment.ScalarFlow.Family.RoundPath.wp, FirBlueprint.Targets.UnifiedFragment.ScalarFlow.Family.RoundPath.traps, FirBlueprint.Targets.UnifiedFragment.ScalarFlow.Family.round_path, FirBlueprint.Targets.UnifiedFragment.ScalarFlow.Family.exhausted") (autoDeps := false)
If the earlier rounds fit and respect the count guards, a 40-byte
request that crosses the address limit traps at any positive gas.
The cursor and source heap still describe the earlier rounds. Nothing
is assumed about the increments of the unpaid round or any later one.
:::
:::proof "scalar-first-unpaid" (uses := "scalar-price-cursor, box-exhaustion, scalar-rounds-meter, scalar-flat-depth")
Track the cursor through each paid operation. Increments preserve it.
Lift the allocator error through the generated import and use the
depth theorem on the actual compiled entry.
:::

:::definition "scalar-forecast" (parent := "contracts") (uses := "scalar-rounds-state, scalar-price-path, scalar-overflow-path") (lean := "FirBlueprint.Targets.UnifiedFragment.ScalarFlow.Family.Prediction, FirBlueprint.Targets.UnifiedFragment.ScalarFlow.Family.firstCount, FirBlueprint.Targets.UnifiedFragment.ScalarFlow.Family.forecastFrom, FirBlueprint.Targets.UnifiedFragment.ScalarFlow.Family.forecast, FirBlueprint.Targets.UnifiedFragment.ScalarFlow.Family.Explains, FirBlueprint.Targets.UnifiedFragment.ScalarFlow.Family.Matches") (autoDeps := false)
The predictor starts with zero rounds paid. Each step checks the next
allocation, then scans the amounts if the value is an ordinary box.
It reports success, the unpaid round, or the failing round and increment
with the prior and attempted counts. Positions start at zero.
:::

:::theorem "scalar-forecast-exact" (parent := "execution") (uses := "scalar-forecast, scalar-flat-entry") (lean := "FirBlueprint.Targets.UnifiedFragment.ScalarFlow.Family.firstCount_spec, FirBlueprint.Targets.UnifiedFragment.ScalarFlow.Family.forecastFrom_spec, FirBlueprint.Targets.UnifiedFragment.ScalarFlow.Family.forecast_spec, FirBlueprint.Targets.UnifiedFragment.ScalarFlow.Family.forecast_correct, FirBlueprint.Targets.UnifiedFragment.ScalarFlow.Family.forecast_returned, FirBlueprint.Targets.UnifiedFragment.ScalarFlow.Family.price_limit, FirBlueprint.Targets.UnifiedFragment.ScalarFlow.Family.invoke_success_iff") (autoDeps := false)
For all admitted payloads and all round lists the predictor describes
the compiled run at every positive gas. Success at any specified gas
requires and suffices that it is positive, that either the input fits
a physical immediate or at most 107,374,156 rounds are requested, and
that every `UInt64` round passes its own count check.
:::
:::proof "scalar-forecast-exact" (uses := "scalar-flat-execution, scalar-first-unpaid")
Induct on the amount list to isolate the crossing, then on the rounds
while maintaining the paid prefix. Use the corresponding export
theorem in each branch. Subtract the 1,024 reserved bytes from the
32-bit space and divide by 40 to obtain the exact round limit.
:::

:::definition "scalar-batch" (parent := "contracts") (uses := "scalar-forecast, scalar-price-path") (lean := "FirBlueprint.Targets.UnifiedFragment.ScalarFlow.Family.call?, FirBlueprint.Targets.UnifiedFragment.ScalarFlow.Family.batch?, FirBlueprint.Targets.UnifiedFragment.ScalarFlow.Family.batchRun?, FirBlueprint.Targets.UnifiedFragment.ScalarFlow.Family.cost, FirBlueprint.Targets.UnifiedFragment.ScalarFlow.Family.batchAfter, FirBlueprint.Targets.UnifiedFragment.ScalarFlow.Family.CanRun, FirBlueprint.Targets.UnifiedFragment.ScalarFlow.Family.allocating") (autoDeps := false)
Compile once and feed a list of scalar inputs to the same export
at depth one. Keep the final store of each call as the next initial
store. An input counts towards the allocation limit exactly when its
boxes require physical storage.
:::

:::theorem "scalar-batch-transfer" (parent := "execution") (uses := "scalar-batch, scalar-price-path") (lean := "FirBlueprint.Targets.UnifiedFragment.ScalarFlow.Family.RoundPath.returns, FirBlueprint.Targets.UnifiedFragment.ScalarFlow.Family.paid_call, FirBlueprint.Targets.UnifiedFragment.ScalarFlow.Family.call_requires") (autoDeps := false)
A successful call on a related store requires room from the current
cursor and the count condition. These hypotheses suffice to return
the input bits, advance the cursor by exactly the total charge, and
reestablish the full execution state for another invocation.
:::
:::proof "scalar-batch-transfer" (uses := "scalar-price-cursor, scalar-first-unpaid, scalar-rounds-trap, scalar-forecast-exact, scalar-flat-depth")
Track the charged prefix through to the return using the same cursor
invariant as for allocation failure. To prove necessity, run the
arithmetic test from the current cursor and rule out each failure
by determinism of the resolved export.
:::

:::theorem "scalar-batch-exact" (parent := "execution") (uses := "scalar-batch") (lean := "FirBlueprint.Targets.UnifiedFragment.ScalarFlow.Family.batch_paid, FirBlueprint.Targets.UnifiedFragment.ScalarFlow.Family.batch_iff, FirBlueprint.Targets.UnifiedFragment.ScalarFlow.Family.cost_eq, FirBlueprint.Targets.UnifiedFragment.ScalarFlow.Family.batchRun_iff, FirBlueprint.Targets.UnifiedFragment.ScalarFlow.Family.batchRun_result") (autoDeps := false)
For a batch of the declared kind the number of rounds times the
number of allocating inputs must be at most 107,374,156. A nonempty
`UInt64` batch additionally requires every round to fit. These
conditions are necessary and sufficient. All returned bits, the
cumulative cursor and the final runtime relation are determined.
:::
:::proof "scalar-batch-exact" (uses := "scalar-batch-transfer")
Induct on the inputs, carrying the state and the remaining room.
Each allocating input spends 40 bytes per round. Small and promoted
`UInt32` inputs can occur in the same batch.
:::

### Applying the scan to captured code

:::theorem "captured-static-admission" (parent := "execution") (uses := "unified-static-scan, unified-program") (lean := "FirBlueprint.Targets.UnifiedFragment.Static.captures, FirBlueprint.Targets.UnifiedFragment.ArrayExtension.capturedAffineNat_unifiedProgram, FirBlueprint.Targets.UnifiedFragment.ArrayExtension.capturedRecursiveLength_unifiedProgram, FirBlueprint.Targets.UnifiedFragment.ArrayExtension.capturedListSum_unifiedProgram") (autoDeps := false)
The affine, recursive length and list sum captures satisfy both
unified admission and the static scan.
:::

:::theorem "captured-raw-returns" (parent := "execution") (uses := "unified-raw-export") (tags := "program-instance, retire-after-return") (lean := "FirBlueprint.Targets.UnifiedFragment.Static.capturedReturns") (autoDeps := false)
For each of those three captures every saturated raw return
determines the cost and gives the export guarantee. This result
does not require a natural-number or list-encoding premise.
The input-specific theorems below identify the numerical answer
and prove termination on their respective domains.
:::
:::proof "captured-raw-returns" (uses := "unified-static-export, captured-static-admission")
Instantiate the static export theorem with the corresponding
captured declaration, arity and ABI.
:::

## Fuel and allocation for the Lean captures

:::definition "captured-counted-rc" (parent := "contracts") (uses := "object-rc-preservation, executable_evaluation") (lean := "FirBlueprint.Targets.CapturedRealAlgorithms.CountedRC") (autoDeps := false)
Alongside an RC derivation and its byte budget, record an actual interpreter
path of the specified length ending in a yielded value in the derived
runtime. This count excludes entry and the terminal inspection.
:::

:::theorem "captured-raw-threshold" (parent := "execution") (uses := "unified-measured-return, source-fuel-runner, unified-program") (lean := "FirBlueprint.Targets.UnifiedFragment.Captures.MeasuredReturn.raw_iff") (autoDeps := false)
For a statically guarded capture a measured return determines both
the first terminal fuel and the only possible source observation.
:::
:::proof "captured-raw-threshold" (uses := "unified-static-guards, unified-static-export")
Raise both runs to the larger fuel to identify their observations.
The guard check then recovers the measured charge of the earlier run.
:::

:::theorem "captured-source-fuel" (parent := "execution") (uses := "captured-natural-costs, source-fuel-runner") (lean := "FirBlueprint.Targets.CapturedRealAlgorithms.CountedRC.entrySteps, FirBlueprint.Targets.CapturedRealAlgorithms.CountedRC.run_iff, FirBlueprint.Targets.UnifiedFragment.Captures.affineRun_iff, FirBlueprint.Targets.ResidentListAlgorithmsWasmBytes.Algorithm.sourceRun_iff, FirBlueprint.Targets.ResidentListAlgorithmsWasmBytes.Algorithm.sourceEvaluates") (autoDeps := false)
For represented inputs on a source heap with all locations below the
allocation cursor, the affine call needs exactly 15 fuel. Both recursive
calls on a list of length $`n` need exactly $`11n+5`. At and above these
bounds the results denote $`(a+b)+(a+1)`, the length and the sum,
respectively. These interpreter bounds apply to arbitrarily large naturals.
:::
:::proof "captured-source-fuel" (uses := "captured-counted-rc, source-run-fuel-threshold")
Count 13 body advances for the affine program and three for the empty
list. At each cons, length projects the tail and binds a literal one.
Sum projects both fields. Each adds three advances for the recursive call
protocol, three for addition, one each for case selection, release and
return, and two for the projections or literal. Named entry and final
inspection add two units in every case.
:::

:::theorem "captured-measured-runs" (parent := "execution") (uses := "unified-measured-return, captured-natural-costs, unified-program-meter, unified-invocation-safety") (lean := "FirBlueprint.Targets.UnifiedFragment.Captures.affineMeasured, FirBlueprint.Targets.UnifiedFragment.Captures.lengthMeasured, FirBlueprint.Targets.UnifiedFragment.Captures.sumMeasured") (autoDeps := false)
For each capture, at any total charge, the meter reports
the exact result and charge at every completing bound. A reserve suffices
there if and only if it covers the input's charge.
:::
:::proof "captured-measured-runs" (uses := "unified-measured-reserve, unified-measured-transfer, captured-counted-rc")
Translate the RC derivation to the unified language. Use the counted
path to fix the fuel threshold and charged replay to identify the total.
:::

:::theorem "captured-metered-exports" (parent := "execution") (uses := "captured-natural-costs, unified-program-meter, concrete-runtime-relation, concrete-export-termination, return-post") (tags := "program-instance, retire-after-return") (lean := "FirBlueprint.Targets.UnifiedFragment.Captures.NaturalExport, FirBlueprint.Targets.UnifiedFragment.Captures.affineExport, FirBlueprint.Targets.UnifiedFragment.Captures.lengthExport, FirBlueprint.Targets.UnifiedFragment.Captures.sumExport") (autoDeps := false)
For each capture one compilation works for every represented input with
a suitable starting store. The interpreter and adapted export agree on a
natural result and the observed heap, world and trace. The length export
needs no additional allocation space. The affine and sum exports require
space for the charges computed from the inputs.
:::
:::proof "captured-metered-exports" (uses := "captured-length-zero, captured-measured-runs, unified-measured-preservation")
Apply export preservation to the metered result at the least completing
fuel. Decoding the natural depends only on the returned value and observed
heap. The heap bound removes the allocation charge for length.
:::

## Exact input domain of recursive length

:::definition "captured-length-spine" (parent := "contracts") (uses := "source-runtime-model") (lean := "FirBlueprint.Targets.CapturedRealAlgorithms.LengthSpine, FirBlueprint.Targets.CapturedRealAlgorithms.spineBytes, FirBlueprint.Targets.CapturedRealAlgorithms.LengthSpine.scan, FirBlueprint.Targets.CapturedRealAlgorithms.LengthSpine.read?") (autoDeps := false)
Length inspects the tag at the current value. Zero ends the
traversal. One requires a successful projection of field 1 and
continues on that value. No head field is read. The executable
test allows one more tag inspection than there are heap cells.
The byte recurrence counts the literal and addition at each return.
:::

:::theorem "captured-spine-reader" (parent := "execution") (uses := "captured-length-spine, captured-natural-costs") (lean := "FirBlueprint.Targets.CapturedRealAlgorithms.EncodedNatList.toSpine, FirBlueprint.Targets.CapturedRealAlgorithms.LengthSpine.unique, FirBlueprint.Targets.CapturedRealAlgorithms.LengthSpine.le_heap, FirBlueprint.Targets.CapturedRealAlgorithms.LengthSpine.scan_iff, FirBlueprint.Targets.CapturedRealAlgorithms.LengthSpine.read_iff") (autoDeps := false)
Every encoded natural list determines such a chain. A finite chain
has a unique length bounded by the heap size. The executable test
recognizes exactly these chains, including ones whose head fields
are outside the natural-number domain.
:::
:::proof "captured-spine-reader"
Field projection determines the next value. A repeated location
would give that value two different remaining lengths. Thus the
heap bound suffices, and induction on the inspection limit proves
the test correct.
:::

:::theorem "captured-spine-cost" (parent := "execution") (uses := "captured-length-spine, captured-natural-costs, concrete-runtime-relation") (lean := "FirBlueprint.Targets.CapturedRealAlgorithms.lengthBytes_eq, FirBlueprint.Targets.CapturedRealAlgorithms.spineBytes_zero_iff, FirBlueprint.Targets.CapturedRealAlgorithms.LengthSpine.free") (autoDeps := false)
The count alone determines the length charge. It is zero exactly
within the immediate range. Every chain in a related heap whose
cursor is within Wasm32 fits this range.
:::
:::proof "captured-spine-cost" (uses := "captured-spine-reader, natural-result-zero")
Each recursive step adds one. Every semantic cell accounts for at
least 32 bytes below the cursor, so the heap bound puts the final
count in range.
:::

:::theorem "captured-spine-source" (parent := "execution") (uses := "captured-length-spine, source-fuel-runner, unified-measured-return") (lean := "FirBlueprint.Targets.CapturedRealAlgorithms.LengthSpine.of_return, FirBlueprint.Targets.CapturedRealAlgorithms.LengthSpine.returns_iff, FirBlueprint.Targets.UnifiedFragment.Captures.spineMeasured") (autoDeps := false)
Any returned observation of recursive length requires a finite
chain. If the allocation cursor exceeds every occupied location,
the named call returns exactly when the test yields some $`n` and
fuel is at least $`11n+5`. The meter reports the specified charge
and the returned value represents $`n`.
:::
:::proof "captured-spine-source" (uses := "captured-spine-reader, captured-counted-rc, unified-static-guards, captured-static-admission, unified-measured-transfer")
Invert the case split under arbitrary saved caller frames. On a
nonempty cell, the tail projection and recursive invocation must
succeed with less fuel. In the other direction, build the counted
execution along that same chain. The scan discharges the guards,
so every raw return is subject to the metered threshold.
:::

:::definition "captured-result-reader" (parent := "contracts") (uses := "natural-operand-decoder") (lean := "FirBlueprint.Targets.CapturedRealAlgorithms.decodeResult?") (autoDeps := false)
Read a singleton i32 result as a natural in the final store.
All other result shapes fail the test.
:::

:::theorem "captured-result-decoding" (parent := "execution") (uses := "captured-result-reader, nat-add-input-domain, return-post") (lean := "FirBlueprint.Targets.CapturedRealAlgorithms.decodedResult") (autoDeps := false)
A refined return of a natural at type `tobject` passes the result
reader and gives exactly the mathematical natural.
:::
:::proof "captured-result-decoding" (uses := "natural-operand-decoding")
The return relation fixes a single i32 lane. Decode its word using
the heap relation in the final store.
:::

:::theorem "captured-length-return" (parent := "execution") (uses := "captured-length-spine, captured-result-reader, concrete-runtime-relation, concrete-export-termination, return-post, unified-measured-return") (tags := "program-instance, retire-after-return") (lean := "FirBlueprint.Targets.CapturedRealAlgorithms.lengthFromReturn") (autoDeps := false)
On any represented input where recursive length returns, one fixed
export realizes the observation without any extra allocation space.
The result reader on the actual Wasm values gives the same count
as the source chain test.
:::
:::proof "captured-length-return" (uses := "captured-raw-returns, captured-spine-source, captured-spine-cost, captured-result-decoding")
Compare the metered return from the general compiled theorem with
the one from the chain. Determinism identifies the returned natural
and the zero charge. The physical result relation supplies the i32
word for the checked decoder.
:::

## Recovering the operands of affine and sum

:::definition "captured-decoded-run" (parent := "contracts") (uses := "captured-result-reader, unified-measured-return, unified-invocation-safety, concrete-runtime-relation, concrete-export-termination, return-post, nat-add-input-domain") (lean := "FirBlueprint.Targets.CapturedRealAlgorithms.DecodedRun") (autoDeps := false)
One final runtime accounts for the observed return, natural value
and exact meter. The source reserve is sufficient exactly when it
covers the charge. Given that much address space, the export returns
a physical result that decodes to the same natural.
:::

:::theorem "captured-decoded-export" (parent := "execution") (uses := "captured-decoded-run, unified-raw-export") (lean := "FirBlueprint.Targets.CapturedRealAlgorithms.decodedExport") (autoDeps := false)
A compiled raw export with a natural result and a measured source
specification satisfies this agreement. The initial representation
can be fixed before the cost is known.
:::
:::proof "captured-decoded-export" (uses := "captured-result-decoding")
Apply the specification to the metered observation supplied by the
raw export. Equality of observations identifies both the source heap
and the returned value. Supply the space bound to the compiled run
and decode its actual result.
:::

:::theorem "captured-addition-required" (parent := "execution") (uses := "nat-add-input-domain, source-fuel-runner") (lean := "FirBlueprint.Targets.CapturedRealAlgorithms.additionRequired") (autoDeps := false)
If a run returns after reaching a saturated external `Nat.add`
binding, both operands denote naturals in the heap at that binding.
:::
:::proof "captured-addition-required" (uses := "nat-add-source-staging, nat-add-success-domain")
Stage the call with its two evaluated operands. The handler cannot
have failed, since a fault ends the run immediately. Invert the
successful request to recover both natural arguments.
:::

:::definition "captured-affine-reader" (parent := "contracts") (uses := "nat-add-input-domain") (lean := "FirBlueprint.Targets.CapturedRealAlgorithms.Affine.read?") (autoDeps := false)
Decode the two inputs in the starting heap with the validation
handler’s natural decoder.
:::

:::theorem "captured-affine-source" (parent := "execution") (uses := "captured-affine-reader, source-fuel-runner, nat-add-input-domain") (lean := "FirBlueprint.Targets.CapturedRealAlgorithms.Affine.read_iff, FirBlueprint.Targets.CapturedRealAlgorithms.Affine.of_return, FirBlueprint.Targets.CapturedRealAlgorithms.Affine.returns_iff") (autoDeps := false)
Every affine return determines both inputs. With all allocated
locations below the fresh cursor, a return occurs exactly when the
reader succeeds and at least 15 fuel units are available.
:::
:::proof "captured-affine-source" (uses := "captured-addition-required, captured-measured-runs, captured-static-admission, unified-static-guards")
The first addition consumes both arguments before any allocation.
Use the resulting naturals to instantiate the exact measured run,
then apply the static check to transfer the threshold to the interpreter.
:::

:::theorem "captured-affine-return" (parent := "execution") (uses := "captured-affine-reader, captured-natural-costs, captured-decoded-run") (tags := "program-instance, retire-after-return") (lean := "FirBlueprint.Targets.CapturedRealAlgorithms.affineFromReturn") (autoDeps := false)
On represented inputs, a successful affine run determines $`a` and
$`b`. Its compiled export decodes to $`(a+b)+(a+1)` with the charge
for all three additions and the literal.
:::
:::proof "captured-affine-return" (uses := "captured-raw-returns, captured-decoded-export, captured-affine-source, captured-measured-runs")
Instantiate the measured theorem with the recovered operands. Supply
the two physical arguments in reverse stack order.
:::

### Running the affine export from a fresh module

:::definition "affine-total" (parent := "contracts") (uses := "captured-natural-costs") (lean := "FirBlueprint.Targets.CapturedRealAlgorithms.Affine.totalBytes, FirBlueprint.Targets.CapturedRealAlgorithms.Affine.promotions") (autoDeps := false)
Count both inputs and the three addition results that exceed the Wasm
immediate range. The body also loads the literal one, which is immediate.
The total charge includes marshalling before entry.
:::

:::theorem "affine-total-bound" (parent := "execution") (uses := "affine-total, address-space") (lean := "FirBlueprint.Targets.CapturedRealAlgorithms.Affine.totalBytes_eq, FirBlueprint.Targets.CapturedRealAlgorithms.Affine.totalBytes_le, FirBlueprint.Targets.CapturedRealAlgorithms.Affine.maximum, FirBlueprint.Targets.CapturedRealAlgorithms.Affine.fits") (autoDeps := false)
On unsigned 32-bit inputs each promotion costs 40 bytes. A fresh module
has room for all five. Both inputs at their maximum attain the bound
of 200 bytes.
:::
:::proof "affine-total-bound"
All sums fit the source tag range. Each target allocation therefore
costs either zero or the size of one promoted tag. Count these terms
in the exact charge and evaluate it at the largest pair.
:::

:::definition "arbitrary-natural-pair" (parent := "contracts") (uses := "source-runtime-model") (lean := "FirBlueprint.Targets.UnifiedFragment.pairRuntime, FirBlueprint.Targets.UnifiedFragment.pairLeft, FirBlueprint.Targets.UnifiedFragment.pairRight") (autoDeps := false)
Interpret the left literal first and the right literal in the resulting
runtime. This determines both source arguments even when either one
needs its own heap object.
:::

:::theorem "natural-allocation-step" (parent := "execution") (uses := "arbitrary-natural-pair, concrete-runtime-relation, address-space, physical-value-relation") (lean := "FirBlueprint.Targets.UnifiedFragment.fresh, FirBlueprint.Targets.UnifiedFragment.marshal, FirBlueprint.Targets.UnifiedFragment.marshalPair") (autoDeps := false)
Start in the actual initial module store. Each natural allocation
advances the cursor by its exact charge, preserves the representation
of existing words and leaves the remaining reserve available. Two
applications construct the source and physical operands together.
:::
:::proof "natural-allocation-step"
Use the heap frontier invariant and the address bound to obtain
a successful allocation. Extend the witness and transport both
closure tables. The second literal preserves the cells needed to
decode the first.
:::

:::theorem "unified-natural-entry" (parent := "execution") (uses := "concrete-runtime-relation, address-space, physical-value-relation") (lean := "FirBlueprint.Targets.UnifiedFragment.taggedNatural, FirBlueprint.Targets.UnifiedFragment.prepareNaturalPair") (autoDeps := false)
Given room for two unsigned 32-bit natural inputs and a further
reserve, the actual allocator constructs both argument words and
leaves the reserve available in the fresh module. The corresponding
source runtime stays empty.
:::
:::proof "unified-natural-entry" (uses := "natural-allocation-step")
Both inputs fit the source tag range, so neither literal changes
the source heap.
:::

:::definition "affine-runner" (parent := "contracts") (uses := "captured-result-reader, unified-checked-acceptance") (lean := "FirBlueprint.Targets.CapturedRealAlgorithms.Affine.run?, FirBlueprint.Targets.CapturedRealAlgorithms.Affine.evaluateNat?, FirBlueprint.Targets.CapturedRealAlgorithms.Affine.evaluate?") (autoDeps := false)
Allocate both arguments in source order. Put the second argument on
top of the Wasm stack, select the named affine export, and decode its
returned word in the final heap. The outer runner first invokes the
production compiler on its program argument.
:::

:::theorem "affine-instructions" (parent := "execution") (uses := "affine-runner, numeric-depth-test") (lean := "FirBlueprint.Targets.CapturedRealAlgorithms.Affine.gas_eq") (autoDeps := false)
For any natural arguments, the compiled runner produces no result
at zero fuel and agrees with fuel one at every positive limit.
:::
:::proof "affine-instructions" (uses := "numeric-depth")
Inspect the generated instructions. The only calls are imports.
Thus once the body can start, more nesting depth has no effect.
:::

:::theorem "affine-natural-execution" (parent := "execution") (uses := "affine-runner, arbitrary-natural-pair, affine-total") (lean := "FirBlueprint.Targets.CapturedRealAlgorithms.Affine.arbitrary, FirBlueprint.Targets.CapturedRealAlgorithms.Affine.evaluateNat_eq") (autoDeps := false)
For any two naturals, a single bound covering their allocation and
the intermediate results suffices. The two thresholds remain 15 source
steps and one level of Wasm fuel, even for multi-limb arguments.
:::
:::proof "affine-natural-execution" (uses := "natural-allocation-step, captured-metered-exports, captured-raw-threshold, captured-static-admission, captured-result-decoding, affine-instructions")
Marshal the inputs, then apply the measured export with the actual
source runtime. The generated body calls imports only, so the first
positive fuel already gives the eventual result.
:::

:::theorem "affine-fresh-execution" (parent := "execution") (uses := "affine-runner, unified-invocation-safety, captured-natural-costs") (tags := "program-instance, retain-control") (lean := "FirBlueprint.Targets.CapturedRealAlgorithms.Affine.executable, FirBlueprint.Targets.CapturedRealAlgorithms.Affine.threshold, FirBlueprint.Targets.CapturedRealAlgorithms.Affine.stable, FirBlueprint.Targets.CapturedRealAlgorithms.Affine.unique") (autoDeps := false)
One compilation covers all pairs of unsigned 32-bit inputs. The raw
interpreter returns exactly from fuel 15 onward. The body reserve is
then sufficient exactly when it covers the measured charge. The
concrete runner also has a least successful fuel and returns the
same natural $`(a+b)+(a+1)` at every greater fuel.
:::
:::proof "affine-fresh-execution" (uses := "affine-total-bound, affine-natural-execution")
Construct the initial state from the two input allocations and use
the metered theorem to relate every successful source observation to
the decoded target result. Wasm successes persist at larger fuel, so
any two successes agree at the larger of their fuel limits.
:::

:::theorem "affine-exact-depth" (parent := "execution") (uses := "affine-runner, numeric-depth-test") (lean := "FirBlueprint.Targets.CapturedRealAlgorithms.Affine.evaluate_eq, FirBlueprint.Targets.CapturedRealAlgorithms.Affine.maximumInput") (autoDeps := false)
The runner on the captured program returns no result at zero Wasm
fuel. At any positive fuel it returns the value of the original Lean
function. With both inputs at $`2^{32}-1` the result is 12884901886.
:::
:::proof "affine-exact-depth" (uses := "affine-natural-execution, affine-total-bound")
Check the generated instruction sequence. All calls go to imports,
so every positive nesting limit produces the same result. Choose a
positive limit above the success threshold to identify that result.
:::

:::theorem "affine-width" (parent := "execution") (uses := "affine-total, affine-runner") (lean := "FirBlueprint.Targets.CapturedRealAlgorithms.Affine.plan_eq, FirBlueprint.Targets.CapturedRealAlgorithms.Affine.diagonal, FirBlueprint.Targets.CapturedRealAlgorithms.Affine.fits_of_width, FirBlueprint.Targets.CapturedRealAlgorithms.Affine.evaluate_width, FirBlueprint.Targets.CapturedRealAlgorithms.Affine.evaluateUInt64, FirBlueprint.Targets.CapturedRealAlgorithms.Affine.maximum64, FirBlueprint.Targets.CapturedRealAlgorithms.Affine.totalBytes_le64") (autoDeps := false)
The allocation bound holds for every pair of inputs of at most
107,374,152 limbs each. On the diagonal this width condition is also
necessary for the bound. On unsigned 64-bit inputs the largest total
charge is 224 bytes.
:::
:::proof "affine-width" (uses := "affine-natural-execution, nat-fragment-diagonal, nat-fragment-rectangle")
The arithmetic fragment and the captured Lean function allocate the
same five potentially large values. Transfer the diagonal cost bound
and use monotonicity at the larger input. Two maximal unsigned words
require two single-limb arguments and three two-limb results.
:::

### Recovering the inputs of recursive sum

:::definition "captured-sum-spine" (parent := "contracts") (uses := "source-runtime-model, nat-add-input-domain") (lean := "FirBlueprint.Targets.CapturedRealAlgorithms.SumSpine, FirBlueprint.Targets.CapturedRealAlgorithms.SumSpine.scan, FirBlueprint.Targets.CapturedRealAlgorithms.SumSpine.read?, FirBlueprint.Targets.CapturedRealAlgorithms.HeadsBefore") (autoDeps := false)
The bounded reader follows tails to any value with tag zero and
decodes each head in the initial heap. The head condition requires
every heap reference read from field zero to precede the fresh cursor.
:::

:::theorem "captured-head-bounds" (parent := "execution") (uses := "captured-sum-spine, concrete-runtime-relation") (lean := "FirBlueprint.Targets.CapturedRealAlgorithms.projectedBefore, FirBlueprint.Targets.CapturedRealAlgorithms.headsBefore") (autoDeps := false)
The heap relation implies the head condition. A heap
reference in any readable constructor field lies below the cursor.
:::
:::proof "captured-head-bounds"
Recover the represented constructor from the live receiver. The
field relation maps the projected reference to a concrete address.
The inverse map supplies the source cell and hence its location bound.
:::

:::theorem "captured-sum-reader" (parent := "execution") (uses := "captured-sum-spine, captured-length-spine, captured-natural-costs") (lean := "FirBlueprint.Targets.CapturedRealAlgorithms.EncodedNatList.toSumSpine, FirBlueprint.Targets.CapturedRealAlgorithms.SumSpine.toSpine, FirBlueprint.Targets.CapturedRealAlgorithms.SumSpine.scan_iff, FirBlueprint.Targets.CapturedRealAlgorithms.SumSpine.read_iff") (autoDeps := false)
Every encoded natural list passes the sum reader. The reader accepts
exactly the sum chains and recovers their elements. Forgetting the
heads gives a length chain of the same size.
:::
:::proof "captured-sum-reader" (uses := "captured-spine-reader")
Induct on the traversal bound. Each recursive step checks both
projections and one natural decode. Distinct tail locations bound
the required number of steps by the heap length plus one.
:::

:::theorem "captured-sum-source" (parent := "execution") (uses := "captured-sum-spine, source-fuel-runner, unified-measured-return, captured-natural-costs") (lean := "FirBlueprint.Targets.CapturedRealAlgorithms.SumSpine.of_return, FirBlueprint.Targets.CapturedRealAlgorithms.SumSpine.returns_iff, FirBlueprint.Targets.UnifiedFragment.Captures.sumSpineMeasured") (autoDeps := false)
Assume every allocated location and each projected head reference
precede the fresh cursor. The captured sum returns exactly when the
reader yields $`xs` and fuel is at least $`11|xs|+5`. The meter
charges for the partial sums computed from right to left.
:::
:::proof "captured-sum-source" (uses := "captured-sum-reader, captured-addition-required, captured-counted-rc, captured-static-admission, unified-static-guards, unified-measured-transfer")
Invert the projections and recurse under the saved caller frames.
Replay the counted tail call to reach the addition. Success supplies
a natural head in the heap *after* recursion. The tail preserved all
locations below the starting cursor, so the same decode succeeds in
the original heap. The counted execution gives sufficiency and the
exact threshold.
:::

:::theorem "captured-sum-return" (parent := "execution") (uses := "captured-sum-spine, captured-natural-costs, captured-decoded-run") (tags := "program-instance, retire-after-return") (lean := "FirBlueprint.Targets.CapturedRealAlgorithms.sumFromReturn") (autoDeps := false)
A returning sum on any represented input determines the list of
naturals read from the initial heap. The compiled export returns
their sum given space for the measured charge. The charge is zero
exactly when the total fits an immediate.
:::
:::proof "captured-sum-return" (uses := "captured-raw-returns, captured-decoded-export, captured-head-bounds, captured-sum-source, captured-zero-charge")
Obtain both location bounds from the representation. Apply the
measured sum theorem to the recovered chain, then decode the
physical output. Every partial sum is bounded by the total.
:::

:::theorem "captured-forward-head" (parent := "execution") (uses := "captured-sum-spine, concrete-runtime-relation, source-fuel-runner") (lean := "FirBlueprint.Targets.CapturedRealAlgorithms.ForwardHead.start, FirBlueprint.Targets.CapturedRealAlgorithms.ForwardHead.finish, FirBlueprint.Targets.CapturedRealAlgorithms.ForwardHead.fresh, FirBlueprint.Targets.CapturedRealAlgorithms.ForwardHead.rejected, FirBlueprint.Targets.CapturedRealAlgorithms.ForwardHead.returns_iff") (autoDeps := false)
Fresh allocation alone does not justify reading heads early. A
two-node source heap passes the allocation bound but fails the
reader. For every $`n` above the source tag limit the run returns
$`n+n` starting at fuel 27. This heap has no concrete representation.
:::
:::proof "captured-forward-head" (uses := "captured-head-bounds, captured-counted-rc")
The outer head points at the next free location. Adding zero to the
inner value $`n` allocates that location. The outer addition reads
the new object twice and releases it after allocating the answer.
:::

### Running length and sum from ordinary lists

:::definition "captured-list-encoder" (parent := "contracts") (uses := "captured-natural-costs, address-space") (lean := "FirBlueprint.Targets.CapturedRealAlgorithms.ListEntry.image, FirBlueprint.Targets.CapturedRealAlgorithms.ListEntry.Words, FirBlueprint.Targets.CapturedRealAlgorithms.ListEntry.bytes, FirBlueprint.Targets.CapturedRealAlgorithms.ListEntry.promotedSums, FirBlueprint.Targets.CapturedRealAlgorithms.ListEntry.prepend?, FirBlueprint.Targets.CapturedRealAlgorithms.ListEntry.encode?") (autoDeps := false)
Start with the immediate empty list. For each cons, encode the tail
first, allocate the natural head, and call the constructor host with
the two words. A promoted head takes space in addition to the cell.
:::

:::theorem "captured-list-entry" (parent := "execution") (uses := "captured-list-encoder, concrete-runtime-relation, captured-sum-spine") (lean := "FirBlueprint.Targets.CapturedRealAlgorithms.fixtureEncodedNatList, FirBlueprint.Targets.CapturedRealAlgorithms.fixtureLocationsBeforeNext, FirBlueprint.Targets.CapturedRealAlgorithms.ListEntry.image_encoded, FirBlueprint.Targets.CapturedRealAlgorithms.ListEntry.image_fixture, FirBlueprint.Targets.CapturedRealAlgorithms.ListEntry.prepend, FirBlueprint.Targets.CapturedRealAlgorithms.ListEntry.encode, FirBlueprint.Targets.CapturedRealAlgorithms.ListEntry.cursor, FirBlueprint.Targets.CapturedRealAlgorithms.ListEntry.encode_iff") (autoDeps := false)
For any list of naturals the encoder succeeds exactly
when the initial cursor plus the input charge fits the address space.
The resulting store represents the source list. Any additional
reserve included in the initial bound remains available for the call.
:::
:::proof "captured-list-entry" (uses := "natural-allocation-step")
Each fresh source constructor preserves reads of the existing spine.
On the target, keep the tail word related through the allocation of
the head. The two successful allocation steps determine the final
cursor, which also proves necessity of the input bound.
:::

:::theorem "captured-list-space" (parent := "execution") (uses := "captured-list-encoder, captured-natural-costs") (lean := "FirBlueprint.Targets.CapturedRealAlgorithms.ListEntry.input_eq, FirBlueprint.Targets.CapturedRealAlgorithms.ListEntry.input_bounds, FirBlueprint.Targets.CapturedRealAlgorithms.ListEntry.sum_tagged, FirBlueprint.Targets.CapturedRealAlgorithms.ListEntry.sum_eq, FirBlueprint.Targets.CapturedRealAlgorithms.ListEntry.sum_fits, FirBlueprint.Targets.CapturedRealAlgorithms.ListEntry.uniform_iff, FirBlueprint.Targets.CapturedRealAlgorithms.ListEntry.input_uniform_iff") (autoDeps := false)
For $`n` unsigned 32-bit elements, $`h` promoted heads and $`s` promoted nonempty suffix
sums, the input costs $`48n+40h` bytes. When the input fits, summing
requires another $`40s` bytes. The largest lengths for which every
word list fits are 48,806,434 for length and 33,554,424 for sum.
:::
:::proof "captured-list-space" (uses := "captured-list-entry")
The space occupied by constructors alone bounds the number of inputs.
Hence the largest possible sum still fits the source tag range and
each promoted result costs 40 bytes. Repeating the largest word
promotes every head and every suffix sum, attaining both worst cases.
:::

:::definition "captured-list-layout" (parent := "contracts") (uses := "numeric-depth-test") (lean := "FirBlueprint.Targets.CapturedRealAlgorithms.ListEntry.listFn, FirBlueprint.Targets.CapturedRealAlgorithms.ListEntry.branch, FirBlueprint.Targets.CapturedRealAlgorithms.ListEntry.consCode, FirBlueprint.Targets.CapturedRealAlgorithms.ListEntry.afterCall, FirBlueprint.Targets.CapturedRealAlgorithms.ListEntry.nilCode, FirBlueprint.Targets.CapturedRealAlgorithms.ListEntry.Layout, FirBlueprint.Targets.CapturedRealAlgorithms.ListEntry.Unary") (autoDeps := false)
Both exports test the empty tag, then the cons tag. The cons arm
projects the tail and calls the same function. Sum also projects the
head. After recursion each arm uses only local operations and imports.
:::

:::theorem "captured-list-depth" (parent := "execution") (uses := "captured-list-layout, concrete-runtime-relation") (lean := "FirBlueprint.Targets.CapturedRealAlgorithms.ListEntry.lengthLayout, FirBlueprint.Targets.CapturedRealAlgorithms.ListEntry.sumLayout, FirBlueprint.Targets.CapturedRealAlgorithms.ListEntry.getTag_read, FirBlueprint.Targets.CapturedRealAlgorithms.ListEntry.cons_read_projections, FirBlueprint.Targets.CapturedRealAlgorithms.ListEntry.nil_fuel, FirBlueprint.Targets.CapturedRealAlgorithms.ListEntry.cons_fuel, FirBlueprint.Targets.CapturedRealAlgorithms.ListEntry.depth") (autoDeps := false)
Given a represented list of length $`n` in a clean store, either
generated function runs out of Wasm fuel exactly below $`3n+2`.
This threshold holds even when an addition could fail for lack of
space on the way back.
:::
:::proof "captured-list-depth"
Check the lowered function, its adapted body and the resolved read
imports. Tag and projection reads preserve the store. The empty
branch needs two levels. Each cons adds one level for each of the
two nested conditionals and one for the recursive call. An imported
call can trap, but never consumes another level of nesting.
:::

:::definition "captured-list-runner" (parent := "contracts") (uses := "captured-list-encoder, unified-checked-acceptance, captured-result-reader, unified-invocation-safety") (lean := "FirBlueprint.Targets.CapturedRealAlgorithms.ListEntry.invoke?, FirBlueprint.Targets.CapturedRealAlgorithms.ListEntry.evaluate?, FirBlueprint.Targets.CapturedRealAlgorithms.ListEntry.Agreement") (autoDeps := false)
Compile the program, encode the list in its fresh store, and run
the named export. The raw invocation distinguishes a missing entry
or failed encoding from a Wasm result. The evaluator then decodes
the returned natural using the final store.
:::

:::theorem "captured-list-execution" (parent := "execution") (uses := "captured-list-runner, captured-list-space") (tags := "program-instance, retain-control") (lean := "FirBlueprint.Targets.CapturedRealAlgorithms.ListEntry.agreement, FirBlueprint.Targets.CapturedRealAlgorithms.ListEntry.Agreement.result, FirBlueprint.Targets.CapturedRealAlgorithms.ListEntry.length, FirBlueprint.Targets.CapturedRealAlgorithms.ListEntry.sum, FirBlueprint.Targets.CapturedRealAlgorithms.ListEntry.length_eq, FirBlueprint.Targets.CapturedRealAlgorithms.ListEntry.listSum_eq, FirBlueprint.Targets.CapturedRealAlgorithms.ListEntry.noRoom, FirBlueprint.Targets.CapturedRealAlgorithms.ListEntry.length_eq_some, FirBlueprint.Targets.CapturedRealAlgorithms.ListEntry.length_words, FirBlueprint.Targets.CapturedRealAlgorithms.ListEntry.sum_words") (autoDeps := false)
For any list of naturals, when the input and operation fit, both exports agree with the
original Lean functions. At length $`n` the first source return takes
$`11n+5` transitions and the first Wasm success takes $`3n+2` levels.
For length, successful evaluation at a given fuel is equivalent to
sufficient nesting and space for the input alone.
:::
:::proof "captured-list-execution" (uses := "captured-list-entry, captured-list-depth, captured-metered-exports, captured-result-decoding, captured-static-admission, captured-raw-threshold")
Apply the measured export to the constructed input. Fuel monotonicity
identifies every completed run with its successful result and store.
The depth calculation supplies all smaller failures. Decode that same
store and use induction on the original list to identify the answer.
:::

### When a suffix sum exceeds the address space

:::definition "captured-add-host" (parent := "contracts") (uses := "concrete-runtime-relation, address-space") (lean := "FirBlueprint.Targets.CapturedRealAlgorithms.NaturalHost.Ready") (autoDeps := false)
A clean store represents the current runtime, uses the combined
provider and agrees on closure descriptors. The cursor is valid,
with no prior reservation for the next operation.
:::

:::theorem "captured-add-boundary" (parent := "execution") (uses := "captured-add-host, physical-value-relation") (lean := "FirBlueprint.Targets.CapturedRealAlgorithms.ListEntry.additionHostDichotomy, FirBlueprint.Targets.CapturedRealAlgorithms.NaturalHost.immediate, FirBlueprint.Targets.CapturedRealAlgorithms.NaturalHost.adds, FirBlueprint.Targets.CapturedRealAlgorithms.NaturalHost.release") (autoDeps := false)
The actual addition import either returns a related natural and
advances the cursor by its exact cost, or traps with the attempted
end address. Only success appends an external event. Releasing the
temporary leaves the cursor and trace unchanged.
:::
:::proof "captured-add-boundary" (uses := "nat-add-space")
Decode the two operands and reduce the provider call to natural
allocation. In the paid case, transfer the response relation through
the external call. Otherwise the operand width bounds rule out
overflow of the limb count, leaving an address-space failure.
:::

:::definition "captured-sum-failure" (parent := "contracts") (uses := "captured-list-layout, captured-add-host, captured-natural-costs") (lean := "FirBlueprint.Targets.CapturedRealAlgorithms.ListEntry.SumImports, FirBlueprint.Targets.CapturedRealAlgorithms.ListEntry.SumMachine.FailedAt, FirBlueprint.Targets.CapturedRealAlgorithms.ListEntry.SumMachine.Outcome") (autoDeps := false)
Split the input into a prefix, a head and a tail. At failure the
cursor equals the initial cursor plus the cost of summing the tail.
Adding the head would exceed the address space. The failed store
records that exact request and the events for the completed tail.
:::

:::theorem "captured-sum-outcome" (parent := "execution") (uses := "captured-sum-failure, captured-list-depth") (tags := "program-instance, retain-control") (lean := "FirBlueprint.Targets.CapturedRealAlgorithms.ListEntry.SumMachine.nil, FirBlueprint.Targets.CapturedRealAlgorithms.ListEntry.SumMachine.suffixTrap, FirBlueprint.Targets.CapturedRealAlgorithms.ListEntry.SumMachine.addTrap, FirBlueprint.Targets.CapturedRealAlgorithms.ListEntry.SumMachine.success, FirBlueprint.Targets.CapturedRealAlgorithms.ListEntry.SumMachine.outcome, FirBlueprint.Targets.CapturedRealAlgorithms.ListEntry.SumMachine.FailedAt.cons, FirBlueprint.Targets.CapturedRealAlgorithms.ListEntry.SumMachine.FailedAt.short") (autoDeps := false)
At depth $`3n+2` the generated sum either returns the mathematical
sum with the exact final cursor or propagates the first failed
allocation. In particular a trap implies that the charge did not fit.
:::
:::proof "captured-sum-outcome" (uses := "captured-add-boundary, captured-list-entry")
Induct on the input. Recursion preserves the head and extends the
mapping of source locations to words. After addition, the newer
result survives release of the older temporary. A trap bypasses
the remaining instructions in both arms of every outer call.
:::

:::theorem "captured-sum-exact" (parent := "execution") (uses := "captured-list-runner, captured-sum-failure") (lean := "FirBlueprint.Targets.CapturedRealAlgorithms.ListEntry.sumOutcome, FirBlueprint.Targets.CapturedRealAlgorithms.ListEntry.sumTrap, FirBlueprint.Targets.CapturedRealAlgorithms.ListEntry.sum_eq_some, FirBlueprint.Targets.CapturedRealAlgorithms.ListEntry.sum_all_iff") (autoDeps := false)
For any list of naturals a decoded answer exists exactly when the
input and all partial sums fit and Wasm fuel is at least $`3n+2`.
A failed encoder prevents invocation. If only a partial sum is too
large, the same trap is observed at every sufficient fuel.
:::
:::proof "captured-sum-exact" (uses := "captured-sum-outcome, captured-list-depth, captured-list-execution, captured-list-space")
Compare the exact cursor on success with the address limit. When
the total charge is too large, only the failed suffix is possible.
Fuel monotonicity fixes its store and message at all larger limits.
:::

:::definition "captured-promotion-failure" (parent := "contracts") (uses := "captured-sum-failure, captured-list-encoder") (lean := "FirBlueprint.Targets.CapturedRealAlgorithms.ListEntry.SumMachine.PromotionFailure, FirBlueprint.Targets.CapturedRealAlgorithms.ListEntry.SumMachine.Exhausted, FirBlueprint.Targets.CapturedRealAlgorithms.ListEntry.SumMachine.exhausted, FirBlueprint.Targets.CapturedRealAlgorithms.ListEntry.SumMachine.failedIndex") (autoDeps := false)
If every partial sum fits a source tag, each failed promotion asks
for 40 bytes. Subtract the affordable promotions and one from the
total number of promotions to find its zero-based index from the left.
:::

:::theorem "captured-first-unpaid" (parent := "execution") (uses := "captured-promotion-failure, captured-list-runner") (lean := "FirBlueprint.Targets.CapturedRealAlgorithms.ListEntry.SumMachine.FailedAt.promotion, FirBlueprint.Targets.CapturedRealAlgorithms.ListEntry.SumMachine.PromotionFailure.cursor, FirBlueprint.Targets.CapturedRealAlgorithms.ListEntry.SumMachine.PromotionFailure.index, FirBlueprint.Targets.CapturedRealAlgorithms.ListEntry.firstOverflow") (autoDeps := false)
The first failing all-maximum 32-bit list has 33,554,425 elements.
At fuel 100,663,277 the export traps at index three with 32 bytes
left, at cursor 4,294,967,264.
:::
:::proof "captured-first-unpaid" (uses := "captured-sum-exact, captured-list-space")
A promoted suffix implies every longer suffix is promoted. The cursor
therefore counts the successful 40-byte allocations from the right.
Apply the formula to a repeated maximal element without constructing
the list or the four-gigabyte store.
:::

### Predicting the result and identifying a trap

:::definition "captured-suffix-end" (parent := "contracts") (uses := "captured-list-encoder, captured-natural-costs") (lean := "FirBlueprint.Targets.CapturedRealAlgorithms.ListEntry.suffixEnd") (autoDeps := false)
At position $`i`, add the cost of summing the suffix beginning at
that position to the cursor after encoding the entire input.
:::

:::theorem "captured-sum-index" (parent := "execution") (uses := "captured-suffix-end, captured-list-runner") (lean := "FirBlueprint.Targets.CapturedRealAlgorithms.ListEntry.suffixEnd_anti, FirBlueprint.Targets.CapturedRealAlgorithms.ListEntry.crossing_unique, FirBlueprint.Targets.CapturedRealAlgorithms.ListEntry.sum_trap_iff") (autoDeps := false)
Write $`E_i` for that end address. With sufficient fuel, a trap at
position $`i` occurs exactly when $`E_{i+1}` fits and $`E_i` does
not. These addresses are the final cursor and the request in the
trap. The trace contains exactly $`n-i-1` completed additions.
:::
:::proof "captured-sum-index" (uses := "captured-sum-exact")
Dropping more heads never increases the suffix charge. This makes
the crossing unique even across a sequence of free additions.
Inspect the actual failed store after the successful suffix.
:::

:::definition "captured-width" (parent := "contracts") (uses := "nat-fragment-prices") (lean := "FirBlueprint.Targets.CapturedRealAlgorithms.ListEntry.Width") (autoDeps := false)
Every input head fits in at most $`k` unsigned 64-bit limbs.
:::

:::theorem "captured-width-limits" (parent := "execution") (uses := "captured-width, captured-list-runner, address-space") (lean := "FirBlueprint.Targets.CapturedRealAlgorithms.ListEntry.length_width_iff, FirBlueprint.Targets.CapturedRealAlgorithms.ListEntry.sum_width_iff, FirBlueprint.Targets.CapturedRealAlgorithms.ListEntry.sum_uint64_iff") (autoDeps := false)
For $`k > 0` and $`n` elements, every length call fits precisely
when $`(80+8k)n` bytes are available. For sum the worst nonempty
input needs $`(120+16k)n-8` bytes. Each call also requires
$`3n+2` levels of nesting. For 64-bit inputs the uniform sum limit
is 31,580,634 elements.
:::
:::proof "captured-width-limits" (uses := "captured-list-execution, captured-sum-exact, nat-fragment-rectangle")
Repeat the largest allowed head. This maximizes both the input
charge and each suffix sum. Every suffix with at least two elements
needs one extra limb, since any candidate that fits has fewer than
$`2^{64}` elements. The one-element suffix saves eight bytes.
:::

:::theorem "captured-overflow64" (parent := "execution") (uses := "captured-suffix-end, captured-list-runner") (lean := "FirBlueprint.Targets.CapturedRealAlgorithms.ListEntry.firstOverflow64") (autoDeps := false)
With 31,580,635 maximal unsigned 64-bit heads, the generated sum
traps at index one. There are 16 bytes left and the two-limb sum
needs 48 bytes. The external trace has 31,580,633 entries.
:::
:::proof "captured-overflow64" (uses := "captured-sum-index, captured-width-limits")
Evaluate the two adjacent suffix charges symbolically, then use
the trap criterion at the exact fuel bound of 94,741,907.
:::

:::definition "captured-sum-predictor" (parent := "contracts") (uses := "captured-list-runner, captured-natural-costs") (lean := "FirBlueprint.Targets.CapturedRealAlgorithms.ListEntry.Receipt, FirBlueprint.Targets.CapturedRealAlgorithms.ListEntry.inspect?, FirBlueprint.Targets.CapturedRealAlgorithms.ListEntry.predictSum") (autoDeps := false)
Price the input, check nesting fuel and fold over the additions
from right to left. Keep the sum, cursor and event count on
success, or the cursor and first failed request with its completed
event count. The inspector reads these fields from a Wasm result.
:::

:::theorem "captured-sum-prediction" (parent := "execution") (uses := "captured-sum-predictor") (lean := "FirBlueprint.Targets.CapturedRealAlgorithms.ListEntry.inspect_sum") (autoDeps := false)
For every natural list and gas limit the prediction agrees with
the inspected result from the production compiler and interpreter.
An unexpected trap or undecodable result is impossible.
:::
:::proof "captured-sum-prediction" (uses := "captured-sum-exact, captured-list-entry")
On paid suffixes the fold maintains the mathematical sum,
cursor and number of successful additions. The first rejected
request fixes the result for every remaining outer call.
:::

:::definition "captured-repeated-sum" (parent := "contracts") (uses := "captured-list-runner, captured-natural-costs") (lean := "FirBlueprint.Targets.CapturedRealAlgorithms.ListEntry.repeatRun, FirBlueprint.Targets.CapturedRealAlgorithms.ListEntry.repeat?, FirBlueprint.Targets.CapturedRealAlgorithms.ListEntry.completed") (autoDeps := false)
Compile once and marshal the list once. Keep its original word and
pass the returned store to each new call. Stop at the first
failure. When space runs out, division of the remaining budget by
the positive cost of one sum gives the number of complete calls.
:::

:::theorem "captured-repeat-boundary" (parent := "execution") (uses := "captured-repeated-sum, captured-sum-failure") (lean := "FirBlueprint.Targets.CapturedRealAlgorithms.ListEntry.reuse, FirBlueprint.Targets.CapturedRealAlgorithms.ListEntry.firstUnpaidCall, FirBlueprint.Targets.CapturedRealAlgorithms.ListEntry.repeated, FirBlueprint.Targets.CapturedRealAlgorithms.ListEntry.repeated_iff") (autoDeps := false)
For a positive number $`r` of calls the space charge is the input
cost plus $`r` times the sum cost. The gas threshold remains
$`3n+2` per call. These conditions are necessary and sufficient
for the last call to return the mathematical sum. On a trap after
$`k` complete calls, the trace has $`kn` events plus those of the
last successfully computed suffix.
:::
:::proof "captured-repeat-boundary" (uses := "captured-sum-outcome, captured-list-entry, captured-list-depth")
Each successful call extends the witness and preserves every
pre-existing list cell. Reuse the same input word under the
extended relation. At the first call that cannot finish, apply the
failed-suffix theorem with its actual starting cursor and trace.
:::

### Distinguishing affine entry and host failures

:::definition "affine-raw-call" (parent := "contracts") (uses := "affine-runner") (lean := "FirBlueprint.Targets.CapturedRealAlgorithms.Affine.invoke?") (autoDeps := false)
Keep the raw result of the named call. Failure before entering the
module, exhausted nesting fuel and a trap are distinct outcomes.
:::

:::theorem "affine-start" (parent := "execution") (uses := "affine-raw-call, nat-fragment-runner") (lean := "FirBlueprint.Targets.CapturedRealAlgorithms.Affine.projection, FirBlueprint.Targets.CapturedRealAlgorithms.Affine.invoke_iff, FirBlueprint.Targets.CapturedRealAlgorithms.Affine.invoke_eq") (autoDeps := false)
The call starts exactly when the two inputs fit. At zero gas the
machine reports fuel exhaustion. Every positive gas gives the
same raw result as gas one, including any trap. Decoding the
successful return recovers the original evaluator.
:::
:::proof "affine-start" (uses := "affine-instructions, affine-natural-execution, natural-allocation-step, nat-fragment-inputs")
The two encoders allocate the same inputs in the same order.
The provider only matters after entry. Inspect the shallow generated
body to transfer the depth bound before result decoding.
:::

:::definition "affine-unpaid" (parent := "contracts") (uses := "captured-add-host, nat-fragment-plan, nat-fragment-first-unpaid") (lean := "FirBlueprint.Targets.CapturedRealAlgorithms.Affine.hostAdd, FirBlueprint.Targets.CapturedRealAlgorithms.Affine.oneWord, FirBlueprint.Targets.CapturedRealAlgorithms.Affine.Prefix, FirBlueprint.Targets.CapturedRealAlgorithms.Affine.paidBeforeFailure, FirBlueprint.Targets.CapturedRealAlgorithms.Affine.FailedAt") (autoDeps := false)
A failed prefix consists of zero, one or two successful additions
followed by a trap. Record the pre-request cursor, the requested
end address and the number of completed additions in the trace.
:::

:::theorem "affine-host-failure" (parent := "execution") (uses := "affine-unpaid, captured-natural-costs") (lean := "FirBlueprint.Targets.CapturedRealAlgorithms.Affine.prefix_of_short") (autoDeps := false)
Given represented operands and insufficient remaining space, the
actual host calls stop at the first unaffordable addition. Its
request agrees with the arithmetic allocation plan.
:::
:::proof "affine-host-failure" (uses := "captured-add-boundary, nat-fragment-diagonal")
Follow the extensions of the operand relation across successful
allocations. The literal one consumes no space, so moving it past
the first addition preserves the failed request. Three successful
allocations would put a valid cursor beyond the address limit.
:::

:::definition "affine-generated-layout" (parent := "contracts") (uses := "affine-raw-call") (lean := "FirBlueprint.Targets.CapturedRealAlgorithms.AffineMachine.affineBody, FirBlueprint.Targets.CapturedRealAlgorithms.AffineMachine.affineFunction, FirBlueprint.Targets.CapturedRealAlgorithms.AffineMachine.ImportAt, FirBlueprint.Targets.CapturedRealAlgorithms.AffineMachine.Layout") (autoDeps := false)
The affine export is function three. Its imports are the literal
one, the decrement operation and natural addition, in that order.
It releases both intermediate sums after allocating the answer.
:::

:::theorem "affine-generated-execution" (parent := "execution") (uses := "affine-generated-layout, captured-add-host") (lean := "FirBlueprint.Targets.CapturedRealAlgorithms.AffineMachine.capturedAffineLayout, FirBlueprint.Targets.CapturedRealAlgorithms.AffineMachine.success, FirBlueprint.Targets.CapturedRealAlgorithms.AffineMachine.trapAtFirstAddition, FirBlueprint.Targets.CapturedRealAlgorithms.AffineMachine.trapAtSecondAddition, FirBlueprint.Targets.CapturedRealAlgorithms.AffineMachine.trapAtThirdAddition") (autoDeps := false)
The production compiler produces this layout. A successful sequence
of imports gives a singleton result at gas one. A trap at any one
of the three additions propagates its actual store and message.
:::
:::proof "affine-generated-execution" (uses := "affine-natural-execution")
Check the adapted function and resolved imports. Execute the local
loads and stores with the physical stack in reverse argument order.
At each call use its host equation to determine the next instruction.
:::

:::theorem "affine-exact-space" (parent := "execution") (uses := "affine-unpaid, affine-raw-call, affine-total") (lean := "FirBlueprint.Targets.CapturedRealAlgorithms.Affine.Prefix.trap, FirBlueprint.Targets.CapturedRealAlgorithms.Affine.affineTrap, FirBlueprint.Targets.CapturedRealAlgorithms.Affine.evaluateNat_eq_some, FirBlueprint.Targets.CapturedRealAlgorithms.Affine.rectangle, FirBlueprint.Targets.CapturedRealAlgorithms.Affine.square, FirBlueprint.Targets.CapturedRealAlgorithms.Affine.firstOverflow") (autoDeps := false)
For arbitrary naturals the evaluator returns the mathematical
answer exactly when gas is positive and the complete charge fits.
For a rectangle of inputs it suffices to check the largest pair.
The diagonal limit is 107,374,152 limbs. At the next width the two
inputs fit and two additions complete. The last request exceeds the
address limit by at least eight bytes.
:::
:::proof "affine-exact-space" (uses := "affine-start, affine-host-failure, affine-generated-execution, affine-exact-depth, affine-width, nat-fragment-diagonal")
Separate failure to marshal from an unpaid addition. In the latter
case propagate the failed host call through the generated function.
For the diagonal, the first unpaid demand in the arithmetic plan
gives both the final cursor and the exact requested end address.
:::

### Calling the affine export in one live store

:::definition "affine-live-call" (parent := "contracts") (uses := "affine-raw-call, affine-total") (lean := "FirBlueprint.Targets.CapturedRealAlgorithms.Affine.inputBytes, FirBlueprint.Targets.CapturedRealAlgorithms.Affine.inputError, FirBlueprint.Targets.CapturedRealAlgorithms.Affine.marshalAt, FirBlueprint.Targets.CapturedRealAlgorithms.Affine.callAt") (autoDeps := false)
Marshal each pair in order into the current heap. On success pass both
physical words to the same module. Keep input errors distinct from a
Wasm depth failure or a trap inside the function.
:::

:::theorem "affine-live-input" (parent := "execution") (uses := "affine-live-call, captured-add-host, address-space") (lean := "FirBlueprint.Targets.CapturedRealAlgorithms.Affine.marshalAt_ok, FirBlueprint.Targets.CapturedRealAlgorithms.Affine.marshalAt_error, FirBlueprint.Targets.CapturedRealAlgorithms.Affine.marshalAt_header, FirBlueprint.Targets.CapturedRealAlgorithms.Affine.marshalAt_address") (autoDeps := false)
If the inputs fit, both values are represented in the extended store
and the trace is unchanged. Otherwise the first failed allocation
determines the error. A limb count that exceeds its header field takes
precedence over address exhaustion at that allocation.
:::
:::proof "affine-live-input" (uses := "unified-natural-entry")
Thread the runtime and witness through the two allocations. Preserve the
first operand across the second allocation. For a failed request, test
the limb count at that cursor before the requested end address.
:::

:::definition "affine-live-success" (parent := "contracts") (uses := "affine-generated-layout, captured-add-host, captured-result-reader") (lean := "FirBlueprint.Targets.CapturedRealAlgorithms.Affine.SuccessOutcome") (autoDeps := false)
A successful call at depth one preserves old locations and returns a
represented natural that decodes to the source result. The successor
state is ready for another invocation.
:::

:::theorem "affine-live-run" (parent := "execution") (uses := "affine-live-call, affine-live-success, affine-unpaid") (lean := "FirBlueprint.Targets.CapturedRealAlgorithms.Affine.successful_execution, FirBlueprint.Targets.CapturedRealAlgorithms.Affine.callAt_depth, FirBlueprint.Targets.CapturedRealAlgorithms.Affine.callAt_zero, FirBlueprint.Targets.CapturedRealAlgorithms.Affine.callAt_error, FirBlueprint.Targets.CapturedRealAlgorithms.Affine.callAt_trap") (autoDeps := false)
After marshalling, depth zero runs out of fuel. All positive depths
agree with depth one. With space for the additions, execution advances
the cursor by their allocation cost and records three events. Otherwise
the first unpaid demand determines the trap and the trace prefix.
:::
:::proof "affine-live-run" (uses := "affine-live-input, affine-generated-execution, affine-host-failure")
Execute each addition and retain the result relation through subsequent
allocations. Release the two temporaries in generated order. Both releases
preserve the new result, the cursor and the event count.
:::

:::definition "affine-batch" (parent := "contracts") (uses := "affine-live-call, nat-fragment-plan") (lean := "FirBlueprint.Targets.CapturedRealAlgorithms.Affine.Batch.Args, FirBlueprint.Targets.CapturedRealAlgorithms.Affine.Batch.Stop, FirBlueprint.Targets.CapturedRealAlgorithms.Affine.Batch.Report, FirBlueprint.Targets.CapturedRealAlgorithms.Affine.Batch.prepend, FirBlueprint.Targets.CapturedRealAlgorithms.Affine.Batch.run?, FirBlueprint.Targets.CapturedRealAlgorithms.Affine.Batch.evaluate?, FirBlueprint.Targets.CapturedRealAlgorithms.Affine.Batch.predict, FirBlueprint.Targets.CapturedRealAlgorithms.Affine.Batch.cost, FirBlueprint.Targets.CapturedRealAlgorithms.Affine.Batch.answers, FirBlueprint.Targets.CapturedRealAlgorithms.Affine.Batch.Completes") (autoDeps := false)
Compile once and thread the returned store through a list of input
pairs. The report contains the decoded answers up to the first stop.
A separate arithmetic predictor uses only gas, the cursor, the event
count and the remaining inputs.
:::

:::theorem "affine-batch-execution" (parent := "execution") (uses := "affine-batch, affine-total, address-space") (lean := "FirBlueprint.Targets.CapturedRealAlgorithms.Affine.Batch.fits, FirBlueprint.Targets.CapturedRealAlgorithms.Affine.Batch.paid_prefix, FirBlueprint.Targets.CapturedRealAlgorithms.Affine.Batch.complete, FirBlueprint.Targets.CapturedRealAlgorithms.Affine.Batch.evaluate_eq, FirBlueprint.Targets.CapturedRealAlgorithms.Affine.Batch.done_iff, FirBlueprint.Targets.CapturedRealAlgorithms.Affine.Batch.completes_iff") (autoDeps := false)
The predictor equals the executable report for every list of natural
pairs and every gas allowance. Completion requires exactly enough space
for the sum of all per-call costs, and positive gas unless the list is
empty. The answers are the source values in order, with three events
per completed call.
:::
:::proof "affine-batch-execution" (uses := "affine-live-run, affine-generated-execution")
Induct on the pairs, keeping the live store as a variable. After a
successful call the same invariant applies with the updated cursor
and trace. At a failure return the previously decoded prefix.
:::

:::theorem "affine-batch-width" (parent := "execution") (uses := "affine-batch, affine-total") (lean := "FirBlueprint.Targets.CapturedRealAlgorithms.Affine.Batch.repeated_cost, FirBlueprint.Targets.CapturedRealAlgorithms.Affine.Batch.rectangle_iff, FirBlueprint.Targets.CapturedRealAlgorithms.Affine.Batch.maximum_width, FirBlueprint.Targets.CapturedRealAlgorithms.Affine.Batch.width_iff, FirBlueprint.Targets.CapturedRealAlgorithms.Affine.Batch.uint32_iff, FirBlueprint.Targets.CapturedRealAlgorithms.Affine.Batch.uint64_iff") (autoDeps := false)
For a rectangular domain the worst batch repeats the two largest inputs.
With at most $`k` limbs per input, $`k>0`, the sharp cost per call is
$`184+40k` bytes. With positive gas a fresh store always completes
21,474,831 calls on 32-bit pairs or 19,173,956 calls on 64-bit pairs.
:::
:::proof "affine-batch-width" (uses := "affine-batch-execution, affine-total-bound, affine-width")
Use monotonicity of the affine allocation plan. At the maximum
$`k`-limb input, each of the three additions needs exactly one
extra limb. Repeating this pair realizes the upper bound.
:::

:::definition "affine-batch-probes" (parent := "contracts") (uses := "affine-batch") (lean := "FirBlueprint.Targets.CapturedRealAlgorithms.Affine.Batch.filler, FirBlueprint.Targets.CapturedRealAlgorithms.Affine.Batch.crossing") (autoDeps := false)
Use a pair with a single 40-byte promotion to position the cursor.
A second pair uses immediate inputs and promotes all three sums.
:::

:::theorem "affine-batch-stop" (parent := "execution") (uses := "affine-batch-probes, affine-batch") (lean := "FirBlueprint.Targets.CapturedRealAlgorithms.Affine.Batch.fillerCost, FirBlueprint.Targets.CapturedRealAlgorithms.Affine.Batch.crossing_prediction, FirBlueprint.Targets.CapturedRealAlgorithms.Affine.Batch.marshal_prediction, FirBlueprint.Targets.CapturedRealAlgorithms.Affine.Batch.crossing_run, FirBlueprint.Targets.CapturedRealAlgorithms.Affine.Batch.marshal_run, FirBlueprint.Targets.CapturedRealAlgorithms.Affine.Batch.first_uint32, FirBlueprint.Targets.CapturedRealAlgorithms.Affine.Batch.first_uint64") (autoDeps := false)
Varying the prefix length makes any one of the three additions trap.
A maximal 32-bit batch extended by one maximal pair fails to marshal its
second operand. With maximal 64-bit pairs the first sum fills the heap
exactly and the second sum traps.
:::
:::proof "affine-batch-stop" (uses := "affine-batch-execution, affine-batch-width")
Factor out the paid prefix and evaluate only the last request. The
trace counts the completed additions, including any from the final call.
:::

### Feeding a physical result back into the export

:::definition "affine-iteration" (parent := "contracts") (uses := "affine-generated-layout, affine-total") (lean := "FirBlueprint.Targets.CapturedRealAlgorithms.Affine.affineStepValue, FirBlueprint.Targets.CapturedRealAlgorithms.Affine.iterateValue, FirBlueprint.Targets.CapturedRealAlgorithms.Affine.iterateCost, FirBlueprint.Targets.CapturedRealAlgorithms.Affine.repeatAffine, FirBlueprint.Targets.CapturedRealAlgorithms.Affine.PhysicalIterate, FirBlueprint.Targets.CapturedRealAlgorithms.Affine.IterationOutcome, FirBlueprint.Targets.CapturedRealAlgorithms.Affine.iterateInputBytes, FirBlueprint.Targets.CapturedRealAlgorithms.Affine.evaluateIterations?") (autoDeps := false)
Keep the right word fixed. After each call, pass the returned word
directly as the new left argument. Input allocation happens once.
The recurrence is $`x_{j+1}=2x_j+b+1`, starting at $`x_0=a`.
:::

:::theorem "affine-iteration-run" (parent := "execution") (uses := "affine-iteration, affine-live-success") (lean := "FirBlueprint.Targets.CapturedRealAlgorithms.Affine.iterateValue_shift, FirBlueprint.Targets.CapturedRealAlgorithms.Affine.iterateValue_step, FirBlueprint.Targets.CapturedRealAlgorithms.Affine.iterateValue_recurrence, FirBlueprint.Targets.CapturedRealAlgorithms.Affine.repeatAffine_of_physicalIterate, FirBlueprint.Targets.CapturedRealAlgorithms.Affine.successful_iterations, FirBlueprint.Targets.CapturedRealAlgorithms.Affine.evaluateIterations_success, FirBlueprint.Targets.CapturedRealAlgorithms.Affine.repeatExecutable") (autoDeps := false)
If the inputs and the cumulative charges fit, the last result decodes
to the corresponding iterate. Each call adds three events, and the
original right operand remains represented after every release.
:::
:::proof "affine-iteration-run" (uses := "affine-live-run, unified-natural-entry")
Induct with a live store carrying both operands. Preserve the right
word through witness extension and use the physical return as the
next operand. Decode only after the final call.
:::

:::theorem "affine-iteration-trap" (parent := "execution") (uses := "affine-iteration, affine-unpaid") (lean := "FirBlueprint.Targets.CapturedRealAlgorithms.Affine.failed_invocation, FirBlueprint.Targets.CapturedRealAlgorithms.Affine.repeatAffine_of_failedPrefix, FirBlueprint.Targets.CapturedRealAlgorithms.Affine.repeatAffine_firstFailure, FirBlueprint.Targets.CapturedRealAlgorithms.Affine.firstFailure_after_successful_iterations, FirBlueprint.Targets.CapturedRealAlgorithms.Affine.repeatExecutable_firstFailure") (autoDeps := false)
When a paid prefix leaves too little room for the next invocation,
the first unpaid addition determines the requested address and
the number of completed events. The evaluator returns no value.
:::
:::proof "affine-iteration-trap" (uses := "affine-iteration-run, affine-host-failure, affine-generated-execution")
Propagate the failing host call through the generated body and then
through the successful prefix, preserving the trap store.
:::

:::theorem "affine-iteration-iff" (parent := "execution") (uses := "affine-iteration") (lean := "FirBlueprint.Targets.CapturedRealAlgorithms.Affine.iterateValue_closedForm, FirBlueprint.Targets.CapturedRealAlgorithms.Affine.iterateCost_recurrence, FirBlueprint.Targets.CapturedRealAlgorithms.Affine.firstUnfitIteration, FirBlueprint.Targets.CapturedRealAlgorithms.Affine.firstFailure_after_successful_iterations_for_more, FirBlueprint.Targets.CapturedRealAlgorithms.Affine.repeatExecutable_failureAfterPrefix, FirBlueprint.Targets.CapturedRealAlgorithms.Affine.evaluateIterations_iff") (autoDeps := false)
After `n` calls the result is `2^n * a + (2^n - 1) * (b + 1)`.
Given room for the original operands, the executable returns that value
exactly when the cumulative cost fits the address space.
:::
:::proof "affine-iteration-iff" (uses := "affine-iteration-run, affine-iteration-trap")
Extend the successful prefix by one step to derive the value and cost
recurrences. If the total exceeds the limit, locate the first unpayable
call and propagate its trap through every longer request.
:::

# Replacing Nat imports with defined functions

:::theorem "resident-host-elimination" (parent := "execution") (lean := "FirBlueprint.Targets.NatFragment.Resident.wp_replaceHostImportWithDefined, FirBlueprint.Targets.NatFragment.Resident.terminatesWith_of_residentReplacement") (autoDeps := false)
The replacement proof follows the compiled immediate-Nat body instruction by
instruction. At each old import call it uses the defined helper's termination
contract. The body weakest precondition then gives termination at the linked export.
:::

:::theorem "resident-nat-fragment" (parent := "execution") (lean := "FirBlueprint.Targets.NatFragment.natFragmentResidentLinkedPreservation") (autoDeps := false)
For every canonical two-input Nat-fragment program the construction yields a
validated, adapted module with zero imports. On represented immediate inputs for
which the fragment evaluator succeeds, its named export runs under `Wasm.HostEnv.empty`,
preserves the calling store and returns the tagged result.
:::

:::proof "resident-nat-fragment" (uses := "resident-host-elimination, nat-fragment-compiler-preservation")
Use the lowered body's layout to replace the operations and establish the export
index and helper target in the closed module.
:::

:::theorem "resident-multistep" (parent := "execution") (lean := "FirBlueprint.Targets.NatFragment.multiStepNatFragmentResidentLinked, FirBlueprint.Targets.NatFragment.multiStepNatFragmentResidentLinked_10_15") (autoDeps := false)
The concrete multi-step program computes `(a+b)+(a+1)`. The compilation and
linking witnesses are unconditional. For each result at most 2147483647, its
encoded word is at most 4294967295. Inputs 10 and 15 produce 36, or `i32 73`.
:::

:::proof "resident-multistep" (uses := "resident-nat-fragment")
Bounding the final sum bounds each intermediate addition. The evaluator succeeds
at every call site, so the closed export leaves the store unchanged.
:::

:::theorem "resident-nat-add" (parent := "execution") (tags := "program-instance, retire-after-linking") (lean := "FirBlueprint.Targets.natAddResidentLinkedPreservation_unconditional, FirBlueprint.Targets.natAddResidentLinked_20_22_unconditional") (autoDeps := false)
For captured Nat.add the proof constructs the lowered and resident-linked
modules, both validations, adaptation and export lookup. When the sum fits the
immediate payload, the empty-host execution returns its tagged word. In
particular, 20 plus 22 returns `i32 85`.
:::

# Executing the production bytes

:::definition "wasm-binary-decoder" (parent := "contracts") (lean := "FirBlueprint.Targets.WasmBinaryDecoder.decodeWasmModule") (leanDocstring := "FirBlueprint.Targets.WasmBinaryDecoder.decodeWasmModule") (autoDeps := false)
:::

The decoder is total on byte arrays. It checks the Wasm 1.0 magic and version,
parses the supported sections and function bodies, and returns a Talos module or
a parse error. Recognition of the header alone would say nothing about the code
at the exported function index.

:::theorem "wasm-binary-roundtrip" (parent := "compiler") (uses := "wasm-binary-decoder, symbolic-module-validation") (lean := "FirBlueprint.Targets.BinaryRoundTrip.decodeModule_encodeValidated") (autoDeps := false)
Given validation, adaptation, compatible indices, instructions and byte bounds,
and empty data or a declared memory, the production encoder yields bytes with
the Wasm header. Decoding recovers the adapted imports, exports and function
count. For each function the proof identifies its type index, common instruction
prefix and the terminal instructions chosen by each translation. The premises
refer to the source module and its adaptation. The bytes and decoded bodies are
outputs of the theorem.
:::

:::theorem "active-data-segment-adaptation" (parent := "compiler") (uses := "wasm-binary-roundtrip") (lean := "FirBlueprint.Targets.BinaryRoundTrip.decodeModule_encodeValidated_memory, FirBlueprint.Targets.BinaryRoundTrip.initialStore_memory_eq_of_memory_eq, FirBlueprint.Targets.BinaryRoundTrip.activeDataSegmentRead_wasmBytes") (leanDocstring := "FirBlueprint.Targets.BinaryRoundTrip.decodeModule_encodeValidated_memory") (autoDeps := false)
`FirTalos.adapt` retains active data segments in the primary memory declaration
using the same `i32`-offset representation emitted by `Fir.Wasm.Emit.Binary` and
recovered by `WasmBinaryDecoder`. Decoding production bytes yields the exact
same `memory` declaration, initialized linear memory bytes, and segment state as
the adapted Talos module. As an unconditional zero-import witness, an exported
`readByte` function loading from a nonempty active data segment returns `i32 42`
from both initialized stores under `Wasm.HostEnv.empty`.
:::

:::theorem "wasm-return-suffix" (parent := "execution") (lean := "FirBlueprint.Targets.BinaryRoundTrip.wp_return_suffix, FirBlueprint.Targets.BinaryRoundTrip.terminatesWith_of_wp_return_suffix") (autoDeps := false)
An explicit return ends execution before any suffix. Removing the suffix preserves
the body weakest precondition, so a body proof ending at the return yields
termination for the defined entry with the encoder's dead suffix in place.
:::

:::theorem "nat-add-wasm-bytes" (parent := "execution") (uses := "wasm-binary-decoder") (tags := "program-instance, retire-after-linking") (lean := "FirBlueprint.Targets.BinaryRoundTrip.natAddWasmBytesPreservation_unconditional, FirBlueprint.Targets.BinaryRoundTrip.natAddWasmBytes_20_22_unconditional") (autoDeps := false)
Starting with the actual Nat.add capture, the theorem constructs successful
`lowerSupported`, `ResidentLinker.linkModule` and `Fir.Wasm.Emit.encodeValidated`
results. The bytes start with `00 61 73 6d 01 00 00 00`. The decoder finds the
export in a module with no imports. For successful source returns whose sum fits
the immediate range, this decoded export terminates under `Wasm.HostEnv.empty`
and preserves its initial store. The concrete corollary has no input hypotheses.
With call-stack arguments `[i32 45, i32 41]` it returns `[i32 85]`, the tagged
encoding of 42.
:::

:::proof "nat-add-wasm-bytes" (uses := "wasm-binary-roundtrip, wasm-return-suffix")
Discharge the encoder's bounds and index obligations for the linked capture.
Identify the decoded entry and helper bodies, then transport their execution
through the terminal-instruction difference. The execution conclusion names
the module obtained by parsing the emitted bytes.
:::

:::theorem "nat-fragment-wasm-bytes" (parent := "execution") (uses := "nat-fragment-source-rules, nat-fragment-backend-profile, wasm-binary-decoder, named-source-entry, executable_evaluation") (lean := "FirBlueprint.Targets.NatFragment.natFragmentWasmBytesPreservation, FirBlueprint.Targets.NatFragment.multiStepNatFragmentWasmBytes, FirBlueprint.Targets.NatFragment.multiStepNatFragmentWasmBytes_10_15, FirBlueprint.Targets.NatFragment.multiStepNatFragmentWasmBytes_max") (autoDeps := false)
Composing resident linking with the symbolic binary round-trip lifts zero-import
byte-level preservation to every canonical immediate `NatFragment` program
satisfying two source-computable 32-bit section size bounds. For the multi-step
`(a+b)+(a+1)` export, production `encodeValidated` yields `\x00asm\x01\x00\x00\x00`
bytes that decode to a zero-import module returning `i32 73` on `(10, 15)` and
`i32 4294967295` on `(0, 2147483646)` under `Wasm.HostEnv.empty`.
:::

:::proof "nat-fragment-wasm-bytes" (uses := "resident-nat-fragment, wasm-binary-roundtrip, wasm-return-suffix")
Identify the linked module from resident preservation with the module used
by the encoder. The round trip recovers the function bodies up to their
return suffixes. Transport the resident execution to the decoded module
using the fact that an explicit return skips that suffix.
:::

:::theorem "resident-arith-wasm-bytes" (parent := "execution") (uses := "arith-fragment, recursive-arithmetic-examples, wasm-binary-roundtrip, wasm-return-suffix") (lean := "FirBlueprint.Targets.ResidentArithZeroImport.factorialWasmBytesZeroImport, FirBlueprint.Targets.ResidentArithZeroImport.triangularSumWasmBytesZeroImport, FirBlueprint.Targets.ResidentArithZeroImport.factorialWasmBytes_5, FirBlueprint.Targets.ResidentArithZeroImport.factorialWasmBytes_10, FirBlueprint.Targets.ResidentArithZeroImport.triangularSumWasmBytes_10") (autoDeps := false)
Multi-import host elimination replaces all six immediate natural operations
(`Nat.add`, `Nat.sub`, `Nat.mul`, `Nat.decEq`, `Nat.decLt`, `Nat.decLe`) with
defined resident Wasm helpers. Through production lowering, linking, binary
encoding, and decoding, recursive `factorial` runs under `Wasm.HostEnv.empty`
for every `n` with `n! ≤ 2147483647` (`5! → i32 241`, `10! → i32 7257601`), and
recursive `triangularSum` returns `i32 111` for input 10 with zero host imports.
:::

:::theorem "resident-heap-object-wasm-bytes" (parent := "execution") (uses := "active-data-segment-adaptation, wasm-return-suffix, scalar-word-and-branch") (lean := "FirBlueprint.Targets.ResidentHeapObjectWasmBytes.terminatesWith_allocCtor_singleObject, FirBlueprint.Targets.ResidentHeapObjectWasmBytes.roundTripLinked, FirBlueprint.Targets.ResidentHeapObjectWasmBytes.uint64BoxCtorRoundTripWasmBytesPreservation, FirBlueprint.Targets.ResidentHeapObjectWasmBytes.uint64BoxCtorRoundTripWasmBytes_word") (leanDocstring := "FirBlueprint.Targets.ResidentHeapObjectWasmBytes.uint64BoxCtorRoundTripWasmBytesPreservation") (autoDeps := false)
Stateful resident linking extends zero-import `.wasm` byte-level preservation
beyond store-preserving immediate arithmetic into real linear-memory heap
allocation. A reusable single-object constructor allocation contract pairs with
the resident bump allocator and `UInt64` scalar boxing helpers. Through
production `lowerSupported`, `ResidentLinker.linkModule`, `encodeValidated`,
and `decodeWasmModule`, the `UInt64` box/constructor round-trip yields a closed
1,776-byte zero-import binary that preserves every `x : UInt64` (including
`0xfedcba9876543210`) under `Wasm.HostEnv.empty`, advancing the linear-memory
heap frontier from `1024` to `1104` with exact readback of both allocated heap
objects.
:::

:::theorem "resident-bignum-nat-add-wasm-bytes" (parent := "execution") (uses := "resident-heap-object-wasm-bytes, nat-add-wasm-bytes") (lean := "FirBlueprint.Targets.ResidentBignumNatAddWasmBytes.terminatesWith_of_decodedCoreModule, FirBlueprint.Targets.ResidentBignumNatAddWasmBytes.natAddImmediateOverflowWasmBytes_unconditional, FirBlueprint.Targets.ResidentBignumNatAddWasmBytes.natAddHeapBignumWasmBytes_unconditional, FirBlueprint.Targets.ResidentBignumNatAddWasmBytes.natAddOverflow_2147483647_1_wasmBytes, FirBlueprint.Targets.ResidentBignumNatAddWasmBytes.natAddChained_2p31_plus_2p31_wasmBytes, FirBlueprint.Targets.ResidentBignumNatAddWasmBytes.natAddHeap_2p65_wasmBytes") (leanDocstring := "FirBlueprint.Targets.ResidentBignumNatAddWasmBytes.natAddHeapBignumWasmBytes_unconditional") (autoDeps := false)
A general core-Wasm 1.0 module transport theorem (`terminatesWith_of_decodedCoreModule`)
lifts `TerminatesWith` proofs from `FirTalos.adapt` directly to the decoded
production binary across `typeIdx` annotations and dead trailing `.unreachable`
suffixes. Applied to the exact 3,722-byte zero-import `Nat.add` binary under
`Wasm.HostEnv.empty`, it establishes both immediate-overflow allocation
(`2147483647 < left + right ≤ 4294967294`, allocating a promoted 1-limb heap
natural at `1024` with frontier `1064`) and arbitrary-precision multi-limb
heap-to-heap addition via `NaturalAddInstallation`. Concrete zero-hypothesis
witnesses verify `2147483647 + 1 = 2147483648`, chained two-call
`2147483648 + 2147483648 = 4294967296` (`2^32`), and two-limb
`2^64 + 2^64 = 2^65`.
:::

:::theorem "heap-allocating-resident-linking" (parent := "execution") (uses := "resident-heap-object-wasm-bytes, resident-bignum-nat-add-wasm-bytes") (lean := "FirBlueprint.Targets.ResidentHeapObjectWasmBytes.uint64BoxCtorRoundTripWasmBytesPreservation, FirBlueprint.Targets.ResidentBignumNatAddWasmBytes.natAddImmediateOverflowWasmBytes_unconditional, FirBlueprint.Targets.ResidentBignumNatAddWasmBytes.natAddHeapBignumWasmBytes_unconditional") (autoDeps := false)
Together, `resident-heap-object-wasm-bytes` and `resident-bignum-nat-add-wasm-bytes`
establish zero-import (`Wasm.HostEnv.empty`) production `.wasm` binary preservation
across stateful linear-memory heap allocation: both heap scalar boxing and
constructor allocation (`UInt64` box + `Option.some` round-trip) and unbounded
multi-limb bignum `Nat.add` execute directly on decoded production binaries
without host imports.
:::

## Reading the calling memory and running the captured lists

:::definition "resident-list-view" (parent := "contracts") (uses := "captured-natural-costs") (lean := "FirBlueprint.Targets.ResidentListAlgorithmsWasmBytes.ConsCell, FirBlueprint.Targets.ResidentListAlgorithmsWasmBytes.ResidentImmediateNatList, FirBlueprint.Targets.ResidentListAlgorithmsWasmBytes.natWord, FirBlueprint.Targets.ResidentListAlgorithmsWasmBytes.slotCount, FirBlueprint.Targets.ResidentListAlgorithmsWasmBytes.readCons?, FirBlueprint.Targets.ResidentListAlgorithmsWasmBytes.readList?") (autoDeps := false)
Nil is the immediate word one. A cons is a live, aligned 48-byte constructor
with tag one, two slots, an immediate natural head and a represented tail.
There is no ordering premise on the addresses. The reader checks the
extent before fetching the fields. It follows the tail and rejects any
revisited pointer.
:::

:::theorem "resident-list-bounds" (parent := "execution") (uses := "resident-list-view") (lean := "FirBlueprint.Targets.ResidentListAlgorithmsWasmBytes.ResidentImmediateNatList.length_unique, FirBlueprint.Targets.ResidentListAlgorithmsWasmBytes.ResidentImmediateNatList.length_bound, FirBlueprint.Targets.ResidentListAlgorithmsWasmBytes.ResidentImmediateNatList.length_fits, FirBlueprint.Targets.ResidentListAlgorithmsWasmBytes.ResidentImmediateNatList.sum_tagged") (autoDeps := false)
A represented list has at most one element per possible aligned start
address in the available Wasm32 memory. Its length therefore fits a
Wasm32 immediate. Even the sum of all the heads fits a source tag, though
that sum may exceed the Wasm32 immediate range.
:::
:::proof "resident-list-bounds"
A fixed pointer determines the length of the list. A repeated address
would have two different suffix lengths. Divide each address by eight
and count the distinct results. There are at most $`2^{29}` of them and
each head is at most $`2^{31}-1`.
:::

:::theorem "resident-list-reader" (parent := "execution") (uses := "resident-list-view") (lean := "FirBlueprint.Targets.ResidentListAlgorithmsWasmBytes.readCons?_iff, FirBlueprint.Targets.ResidentListAlgorithmsWasmBytes.readList?_iff, FirBlueprint.Targets.ResidentListAlgorithmsWasmBytes.readList?_selfLoop, FirBlueprint.Targets.ResidentListAlgorithmsWasmBytes.ResidentImmediateNatList.unique") (autoDeps := false)
The reader returns a list precisely when the input word represents that
list in the given memory. This determines all elements uniquely. A
non-nil cell pointing to itself is rejected.
:::
:::proof "resident-list-reader" (uses := "resident-list-bounds")
Induct on the traversal budget for soundness. For completeness use the
slot bound and induct on the representation. All previously visited
pointers represent longer suffixes, so the current cell is fresh.
:::

:::theorem "resident-list-source-input" (parent := "execution") (uses := "resident-list-view, captured-natural-costs") (lean := "FirBlueprint.Targets.ResidentListAlgorithmsWasmBytes.sourceInput, FirBlueprint.Targets.ResidentListAlgorithmsWasmBytes.sourceRuntime, FirBlueprint.Targets.ResidentListAlgorithmsWasmBytes.ResidentImmediateNatList.encoded, FirBlueprint.Targets.ResidentListAlgorithmsWasmBytes.ResidentImmediateNatList.fresh") (autoDeps := false)
Project the visited cells into a source heap, using the aligned address
divided by eight as the location. The resulting argument represents the
same list and every location is below the source allocation cursor.
This projection concerns the fields read by the two algorithms. It
asserts no global heap relation for unrelated memory.
:::
:::proof "resident-list-source-input" (uses := "resident-list-bounds")
Use the header and the two stored words to prove the tag and field
equations at each visited location. Apply the induction hypothesis to
the tail inside the same heap.
:::

:::theorem "resident-list-algorithms-wasm-bytes" (parent := "execution") (uses := "heap-allocating-resident-linking, captured-list-algorithms, resident-list-view") (tags := "program-instance, retire-after-linking") (lean := "FirBlueprint.Targets.ResidentListAlgorithmsWasmBytes.capturedRecursiveLengthWasmBytes_unconditional, FirBlueprint.Targets.ResidentListAlgorithmsWasmBytes.capturedListSumWasmBytes_unconditional, FirBlueprint.Targets.ResidentListAlgorithmsWasmBytes.ProductionBinary.checkedDecOnce, FirBlueprint.Targets.ResidentListAlgorithmsWasmBytes.capturedRecursiveLength_7_5_wasmBytes, FirBlueprint.Targets.ResidentListAlgorithmsWasmBytes.capturedListSum_7_5_30_wasmBytes") (leanDocstring := "FirBlueprint.Targets.ResidentListAlgorithmsWasmBytes.capturedListSumWasmBytes_unconditional") (autoDeps := false)
Both captured functions compile to closed binaries that run under the
empty host. For represented inputs with immediate results, the decoded
exports leave the store unchanged. In the examples, length returns two
(word five), and sum returns 42 (word 85). The installed checked
decrement helper leaves tagged operands unchanged.
:::

:::theorem "resident-list-source-trace" (parent := "execution") (uses := "resident-list-view, captured-natural-costs, unified-program-meter") (lean := "FirBlueprint.Targets.ResidentListAlgorithmsWasmBytes.Algorithm.trace, FirBlueprint.Targets.ResidentListAlgorithmsWasmBytes.Algorithm.trace_size, FirBlueprint.Targets.ResidentListAlgorithmsWasmBytes.Algorithm.final, FirBlueprint.Targets.ResidentListAlgorithmsWasmBytes.Algorithm.SourceResult, FirBlueprint.Targets.ResidentListAlgorithmsWasmBytes.Algorithm.sourceResult, FirBlueprint.Targets.ResidentListAlgorithmsWasmBytes.promotions, FirBlueprint.Targets.ResidentListAlgorithmsWasmBytes.promotedBytes, FirBlueprint.Targets.ResidentListAlgorithmsWasmBytes.sumRun_iff, FirBlueprint.Targets.ResidentListAlgorithmsWasmBytes.sumMetered") (autoDeps := false)
Each nonempty suffix contributes one addition on return from its tail.
The source heap stays unchanged. Even when a sum outgrows the target
immediate range, the interpreter returns the exact source tag at fuel
$`11n+5` and above. The meter totals 40
bytes for each nonempty suffix whose sum exceeds $`2^{31}-1`.
:::
:::proof "resident-list-source-trace" (uses := "resident-list-reader, resident-list-source-input, resident-list-bounds, captured-counted-rc, unified-entry-replay, unified-meter-exact")
Use counted derivations with the known head and recursive result.
Source additions of tagged results append one event. The Wasm32 cost
is zero for an immediate result and one promoted cell otherwise.
:::

:::theorem "resident-list-agreement" (parent := "execution") (uses := "resident-list-view, resident-list-source-trace, resident-list-algorithms-wasm-bytes") (lean := "FirBlueprint.Targets.ResidentListAlgorithmsWasmBytes.Algorithm.agreement") (autoDeps := false)
For each algorithm, fix a closed production binary. Reading the actual
calling memory supplies the source input. The named source and decoded
export agree on the result, and the export leaves the calling store
unchanged. Length covers every recognized list. Sum requires that its
result fit the target immediate range.
:::
:::proof "resident-list-agreement" (uses := "resident-list-reader, resident-list-bounds")
Use the recognized list for both the projected source run and the
execution theorem for the decoded module. The slot bound discharges the
length condition.
:::

:::theorem "resident-list-placement" (parent := "execution") (uses := "resident-list-view") (lean := "FirBlueprint.Targets.ResidentListAlgorithmsWasmBytes.indexedImage, FirBlueprint.Targets.ResidentListAlgorithmsWasmBytes.indexedImage_eq, FirBlueprint.Targets.ResidentListAlgorithmsWasmBytes.place?, FirBlueprint.Targets.ResidentListAlgorithmsWasmBytes.placement, FirBlueprint.Targets.ResidentListAlgorithmsWasmBytes.pagesFor, FirBlueprint.Targets.ResidentListAlgorithmsWasmBytes.pagesFor_le_iff, FirBlueprint.Targets.ResidentListAlgorithmsWasmBytes.pagesFor_wasm32, FirBlueprint.Targets.ResidentListAlgorithmsWasmBytes.image?, FirBlueprint.Targets.ResidentListAlgorithmsWasmBytes.image?_iff, FirBlueprint.Targets.ResidentListAlgorithmsWasmBytes.image_roundTrip") (autoDeps := false)
A contiguous image starts after 1,024 reserved bytes, then uses 48 bytes
per cons. With immediate heads it fits exactly through 89,478,464 elements
in the Wasm32 address model. The builder chooses the least page count.
Reading the image recovers the original list. Placement into an existing
interval leaves every byte outside it unchanged.
:::
:::proof "resident-list-placement" (uses := "resident-list-reader")
Divide each relative byte address by 48 to select the constructor and use
the remainder to select the byte. Prove equality with the sequence of
constructor writes, then use its layout theorem.
:::

:::theorem "resident-list-contiguous-agreement" (parent := "execution") (uses := "resident-list-placement, resident-list-source-trace") (lean := "FirBlueprint.Targets.ResidentListAlgorithmsWasmBytes.Algorithm.contiguousAgreement") (autoDeps := false)
Given the mathematical list within these bounds, construct a calling
memory and prove agreement with the decoded binary. The sum condition
remains. The caller supplies the other store components.
:::
:::proof "resident-list-contiguous-agreement" (uses := "resident-list-agreement")
Compose the placement round trip and the theorem for arbitrary recognized
calling memories.
:::

# Cycle 6 formalization frontier

These Cycle 6 slices extend the unified compiler proof and the closed
resident binaries.

:::theorem "resident-list-sum-bignum-release-wasm-bytes" (parent := "execution") (uses := "resident-list-algorithms-wasm-bytes, resident-bignum-nat-add-wasm-bytes") (tags := "program-instance, retire-after-linking") (lean := "FirBlueprint.Targets.ResidentListSumBignumWasmBytes.capturedListSumBignumReleaseWasmBytes, FirBlueprint.Targets.ResidentListSumBignumWasmBytes.capturedListSumOverflowWasmBytes, FirBlueprint.Targets.ResidentListSumBignumWasmBytes.capturedListSumTwoLimbReleaseWasmBytes, FirBlueprint.Targets.ResidentListSumBignumWasmBytes.capturedListSumThreeLimbCarryWasmBytes, FirBlueprint.Targets.ResidentListSumBignumWasmBytes.releaseWrapperLeafWasmBytes") (autoDeps := false)
The captured recursive `List.sum` compiles to a closed production `.wasm`
binary that runs under `Wasm.HostEnv.empty`. Summing `[1, 1, 2147483647]`
promotes the inner sum to a heap natural and returns `2147483649`.
Summing `[1, 2^64, 2^64]` returns `2^65 + 1` and summing
`[1, 2^128 - 1, 2^128 - 1]` carries into a third limb. Both runs free
the two temporary bignum headers while preserving the shared input.
The binary's release wrapper satisfies the shared count-one leaf decrement
refinement (`terminatesWith_installedDecrementLeaf`) for represented heaps.
:::

:::theorem "resident-shared-sum-source" (parent := "execution") (uses := "captured-natural-costs, unified-program-meter") (lean := "FirBlueprint.Targets.ResidentSharedSum.start, FirBlueprint.Targets.ResidentSharedSum.finish, FirBlueprint.Targets.ResidentSharedSum.bytes, FirBlueprint.Targets.ResidentSharedSum.sharedRun_iff, FirBlueprint.Targets.ResidentSharedSum.sharedMeasured, FirBlueprint.Targets.ResidentSharedSum.twoLimbBytes, FirBlueprint.Targets.ResidentSharedSum.carryBytes") (autoDeps := false)
For the list $`[1,n,n]` with a shared input natural above the source tag
range, the source returns $`1+2n` from fuel 38 onward. It leaves the input
intact and releases the two intermediate cells. The meter
counts all three allocations for every such input.
:::
:::proof "resident-shared-sum-source" (uses := "captured-counted-rc, unified-entry-replay, unified-meter-exact")
The innermost addition allocates a copy of the input. The next one adds
that copy to the shared input and releases the copy. The outermost one
adds one and releases the previous result.
:::

:::theorem "resident-sum-frontier" (parent := "execution") (uses := "resident-list-sum-bignum-release-wasm-bytes, unified-program-meter") (lean := "FirBlueprint.Targets.ResidentListSumBignumWasmBytes.payload, FirBlueprint.Targets.ResidentListSumBignumWasmBytes.payload_eq, FirBlueprint.Targets.ResidentListSumBignumWasmBytes.Output, FirBlueprint.Targets.ResidentListSumBignumWasmBytes.Agreement, FirBlueprint.Targets.ResidentListSumBignumWasmBytes.overflowRead, FirBlueprint.Targets.ResidentListSumBignumWasmBytes.SharedInput, FirBlueprint.Targets.ResidentListSumBignumWasmBytes.twoLimbInput, FirBlueprint.Targets.ResidentListSumBignumWasmBytes.carryInput, FirBlueprint.Targets.ResidentListSumBignumWasmBytes.overflowAgreement, FirBlueprint.Targets.ResidentListSumBignumWasmBytes.twoLimbAgreement, FirBlueprint.Targets.ResidentListSumBignumWasmBytes.carryAgreement") (autoDeps := false)
For the three decoded runs, reading the returned natural's limbs yields
the source answer. The change in the Wasm heap cursor equals the charge
measured on the source. It is 80 bytes for immediate overflow, 144 bytes
for the shared two-limb input and 160 bytes for the carry into a third limb.
:::
:::proof "resident-sum-frontier" (uses := "resident-list-source-trace, resident-shared-sum-source")
Check the input words and shared references. Recover the result from
the length and limb fields of each verified live object. Compare the
initial and final global cursor values, counting the freed intermediates
as well as the live result.
:::

:::theorem "unified-reuse-and-closures-extension" (parent := "execution") (tags := "open") (uses := "unified-array-extension, reuse-exact-budgets") (autoDeps := false)
Extend the six-axis unified compiler spine with in-place constructor reuse
(`.reset` and `.reuse`), closure creation (`.pap`), and application of existing
closures (`.fvar`). Applying a closure to too few arguments allocates a new
closure with the combined captures.

The host must install the generated dispatch and descriptor tables at
entry, and `ClosureTablesAgree` must relate both tables to the refinement
witness. With this agreement and a heap-capable result ABI (`.object` or
`.tobject`), the {bpref "unified-reuse-closure-pap-frame"}[PAP step] preserves
the unified runtime relation, the tail reserve, and existing reuse capacities.
The {bpref "unified-reuse-closure-underapplication-candidate"}[underapplication row]
identifies the exact matcher and the descriptor for the combined captures.
Under program name uniqueness, the
{bpref "unified-reuse-closure-underapplication-body"}[branch body theorem]
also rules out a different body for the same matcher when all selected
targets come from the program.
For a mapped live closure with those hypotheses, the
{bpref "unified-reuse-closure-underapplication-match"}[first matching guard]
selects this body. Given a related pending application and related new
arguments, the {bpref "unified-reuse-closure-underapplication-frame"}[capture reads and allocation]
preserve the execution state.

The {bpref "unified-reuse-closure-underapplication-dispatch"}[compiled let theorem]
connects these steps. The {bpref "unified-reuse-closure-consumption"}[matching host call]
consumes the original closure and retains shared captures. The
{bpref "unified-reuse-closure-underapplication-arguments"}[compiled arguments]
run in the resulting store. The proof follows both machines through the
binding of the new closure and leaves the continuation arbitrary.

The {bpref "unified-reuse-closure-pap-underapply"}[two-let simulation]
starts with a compiled PAP, then calls the closure before any intervening
operation. When the call still leaves parameters unfilled, the original
closure dies and the next address holds the combined captures. The proof
accounts for both allocations, even though only one closure remains live.
At {bpref "unified-reuse-closure-pap-entry"}[module entry], related arguments
cannot contain heap references. Later in execution only
{bpref "unified-reuse-closure-retain-counts"}[captured locations]
need extra count space.

The {bpref "unified-reuse-closure-pap-rc-call"}[block simulation]
allows a sequence of checked increments and decrements on the new closure
before the call. The {bpref "unified-reuse-closure-rc-safe"}[count test]
requires every intermediate count to stay positive and fit the header.
A shared closure survives the call. Its nonpersistent captures gain one
reference per occurrence. When the block returns the new closure, the
{bpref "unified-reuse-closure-pap-rc-return"}[named export theorem]
connects both runners from related entry arguments. The source fuel
threshold is seven plus the number of count instructions.

Can the caller apply this returned closure? The
{bpref "unified-reuse-closure-enlarged-criterion"}[initial count and liveness test]
looks at both rows before either allocation. In particular, the first
closure may occur in the supplied arguments. If the call consumes its
last reference, the new closure can contain a dead address. An exclusive
take can still transfer that address. A shared take tries to retain it
and fails. Keeping an extra reference to the first closure avoids this
failure in the two-call example.

For a void parameter the compiler emits an erased zero. The
{bpref "unified-reuse-closure-void-criterion"}[single argument criterion]
explains why ordinary compilation can differ. The
{bpref "unified-reuse-closure-pap-operands-void"}[normalized operand row]
covers even a variable in a void position when it evaluates to the erased
value. Other intervening code, arbitrary void values and saturated calls
remain outside this result.

The {bpref "unified-reuse-closure-pap-call"}[shape check after a PAP]
connects the new cell to the shape check. A strict underapplication
records the combined capture count. Saturation clears the result shape.
This distinction alone does not guarantee a compatible matcher.

For a compatible underapplication, the
{bpref "unified-reuse-closure-generated-dispatch"}[generated call theorem]
derives both IDs and successful source consumption. It traces the adapted
call back to the runtime operations in the lowered module. A bound on the
size of that array suffices for both installed tables. The
{bpref "unified-reuse-closure-ready"}[capture count bound] accounts
for repeated references before consumption. The
{bpref "unified-reuse-closure-shared-count"}[exact shared count] also
covers a parent among its own captures. To use the enlarged closure again,
the {bpref "unified-reuse-closure-enlarged-ready"}[next count bound]
charges old and new captures together in the post-consumption heap.
The {bpref "unified-reuse-closure-mixed-witness"}[mixed execution] exercises
reset, retained reuse, PAP, underapplication, and saturation in one export.

The {bpref "unified-reuse-closure-tagged-boundary"}[tagged result counterexample]
shows why the return ABI needs a guard. The
{bpref "unified-reuse-closure-candidate-boundary"}[missing matcher counterexample]
has a `.tobject` PAP and agreeing generated tables. Its closure application
passes the production closure-flow and let checks, but the reached callee has
no matcher for the actual capture count and argument ABI.

The remaining induction needs an admission invariant relating each reached
closure's origin, capture descriptor, and call arguments to the exact row in
the selected compiler table. It must carry that invariant through reset,
reuse, decrement, calls, and joins. The
{bpref "unified-reuse-closure-reuse-alignment"}[constructor witness updates]
preserve alignment, but the induction must connect them to actual paths,
maintain the live-reference and count bounds, and establish the installed
table and operation bounds at entry. For saturated calls the
{bpref "closure-call-closure"}[closed-ingress contract] still needs statement
review and a derivation of `SaturatedClosureCallResolution.closedIngressTarget`
from maintained source invariants.
:::

:::theorem "unified-reuse-closure-allocation-budget" (parent := "execution") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.allocateClosure_withReserve") (autoDeps := false)
Given valid target and descriptor IDs, a fitting arity, and typed captures,
the concrete allocator can create the closure using its aligned header and
capture extent while retaining the continuation's byte reserve.
:::

:::theorem "unified-reuse-closure-pap-frame" (parent := "execution") (uses := "concrete-runtime-relation") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.partialApply_preservesExecutionState") (autoDeps := false)
For related Wasm operands, valid entries in the agreeing closure tables, and
a heap-capable result ABI, the partial-application host operation succeeds
within the closure's allocation charge. Its returned address represents the
fresh source closure. The unified runtime frame holds with the tail reserve,
and tracked reuse capacity evidence transports to the extended heap.
:::

:::proof "unified-reuse-closure-pap-frame" (uses := "unified-reuse-closure-allocation-budget")
Decode the related operands and construct the allocation from its byte charge.
The fresh-prefix theorem transports the old header capacities, while witness
extension and the unchanged host tables preserve closure-table agreement.
:::

:::theorem "unified-reuse-closure-underapplication-candidate" (parent := "execution") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.underapplicationCandidate_mem") (autoDeps := false)
For a selected target, a nonempty ABI-compatible argument row that leaves
parameters unfixed, and a heap-capable result ABI, the production candidate
list contains the matcher for that target, arity, and old capture count. Its
branch allocates a closure with the combined parameter prefix as its descriptor.
:::

:::theorem "unified-reuse-closure-underapplication-body" (parent := "execution") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.underapplicationCandidate_body_iff") (autoDeps := false)
Suppose declaration names are unique and every selected closure target
belongs to the program. Fix a selected target with known parameter kinds,
nonempty ABI-compatible arguments that leave parameters unfixed, and a
heap-capable result ABI. Among all emitted candidates, the matcher for this
name, arity and capture count occurs with exactly one possible branch body.
The body consists of the fixed-field loads, the supplied argument code,
a `partialApply` call with the combined parameter prefix, and a store to
the result local.
:::

:::proof "unified-reuse-closure-underapplication-body" (uses := "unified-reuse-closure-underapplication-candidate")
Invert the compiler's candidate enumeration. The matcher fixes the name
and capture count. Name uniqueness recovers the declaration, so the
parameter lookup gives the same ABI. Strict underapplication rules out
a saturated call. Conversely, the candidate membership theorem supplies
the branch with this body.
:::

:::theorem "unified-reuse-closure-underapplication-match" (parent := "execution") (uses := "concrete-runtime-relation") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.firstUnderapplicationMatch") (autoDeps := false)
Suppose the selected declarations come from a program with unique names.
A live mapped closure names a selected target with known parameter kinds.
Its nonempty, compatible arguments leave parameters unfixed and the result
ABI can represent a heap object. Given runtime refinement, agreement of
the closure tables and cases for the generated candidate list, the list
splits at a first match. Every earlier guard returns zero. This guard
returns one. Its source branch contains the fixed-field reads, argument code,
partial-application call for the combined prefix and result store.
:::

:::proof "unified-reuse-closure-underapplication-match" (uses := "unified-reuse-closure-underapplication-body")
Use the reverse direction of the body characterization to exhibit a row
with the right matcher. Runtime refinement yields the first nonzero guard
and identifies its name, arity and capture count. Apply the forward
direction to this row to recover its body, even if the table repeats it.
:::

:::theorem "unified-reuse-closure-underapplication-frame" (parent := "execution") (uses := "concrete-runtime-relation") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.underapplication_preservesExecutionState") (autoDeps := false)
For a supported function, assume a related pending closure application,
the closure address in its local and a successful adaptation of the
fixed-field reads. The old capture kinds and the related new arguments
must refine successive slices of the parameter ABI, leaving at least one
parameter unfilled. Assume a fitting arity, valid target and combined
descriptor lookups, a heap-capable result ABI and an execution state with
the allocation charge plus a reserve. The reads assemble physical captures.
The host call on these captures followed by the new arguments returns an
address related to the fresh closure and preserves the execution state
with the reserve, extending the witness and transporting header capacities.
:::

:::proof "unified-reuse-closure-underapplication-frame" (uses := "unified-reuse-closure-pap-frame")
Derive the physical capture list from the adapted reads, accounting for
erased fields. Refine the new arguments to the next parameter slice.
Append the operand relations and identify the two slices with the combined
prefix before applying the partial-application allocation theorem.
:::

:::theorem "unified-reuse-closure-consumption-fields" (parent := "execution") (uses := "core-fragment-all-object-fields") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.allObjectFields_takeClosureApplication") (autoDeps := false)
Each object field of a constructor in the source heap holds an object
reference, possibly a tagged one. Successful closure consumption preserves
this invariant for persistent, exclusive and shared closures.
:::

:::proof "unified-reuse-closure-consumption-fields"
A persistent closure leaves the heap alone. Releasing an exclusive closure
changes its count and liveness but leaves its payload intact. For a shared
closure, first decrease the parent count, then follow the ordered fold over
the captures. Each heap reference increments a count without changing the
payload. All other values leave the heap unchanged.
:::

:::theorem "unified-reuse-closure-consumption" (parent := "execution") (uses := "concrete-runtime-relation") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.closureMatch_preservesExecutionState") (autoDeps := false)
Suppose the execution state relates a live mapped closure to a concrete
address. Assume successful source consumption and sufficient reference-count
capacity to retain the captures after decreasing the parent count. A matcher
for the exact name, arity and fixed count returns one and records the typed
capture snapshot. The resulting store represents the consumed source state
with the same witness and allocation reserve. Existing header capacities
are preserved.
:::

:::proof "unified-reuse-closure-consumption" (uses := "unified-reuse-closure-consumption-fields")
Use the concrete matcher refinement to obtain its new store, snapshot and
unchanged heap cursor. Transport the constructor field invariant across
source consumption. The store frame preserves the installed provider and
both closure tables, so the original reserve is still available.
:::

:::theorem "unified-reuse-closure-underapplication-arguments" (parent := "execution") (uses := "concrete-runtime-relation") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.compiledUnderapplication_preservesExecutionState") (autoDeps := false)
For a supported function with a related pending closure application, assume
the closure local is available and the combined prefix adapts successfully.
Let the new arguments compile and evaluate in related locals. The captures
and arguments must refine successive parameter slices and leave parameters
unfilled. Assume a fitting arity, a heap-capable result, valid target and
descriptor entries, and the allocation charge plus a reserve. The prefix
assembles the physical arguments in order. The host call on this stack
returns a related fresh closure and preserves the execution state with the
reserve, witness extension and header capacity transport.
:::

:::proof "unified-reuse-closure-underapplication-arguments" (uses := "unified-reuse-closure-underapplication-frame")
Split adaptation at the end of the fixed-field reads. The ordinary argument
compiler gives the physical arguments and their relation to the evaluated
values. Apply the capture and allocation theorem to these arguments, then
compose the two stack computations in call order.
:::

:::theorem "unified-reuse-closure-count-zero" (parent := "execution") (uses := "unified-reuse-closure-retains-location") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.retainCount_eq_zero") (autoDeps := false)
An address occurs zero times in the retain count exactly when the
list contains no object reference to that address.
:::

:::proof "unified-reuse-closure-count-zero"
Inspect each kind of value. Only a heap object at this address
passes the test. Use the zero-count criterion for a list.
:::

:::definition "unified-reuse-closure-retain-demand" (parent := "execution") (uses := "unified-reuse-closure-retains-location") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.retainDemand") (autoDeps := false)
For the W6 retention premise, reserve one spare increment at a
referenced persistent cell. The runtime skips the update, but the
premise checks the same count at each occurrence. For an ordinary
cell reserve as many increments as there are references in the row.
:::

:::theorem "unified-reuse-closure-demand-bound" (parent := "execution") (uses := "unified-reuse-closure-retain-demand") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.retainDemand_le") (autoDeps := false)
For a referenced address the required room is at most its multiplicity.
:::

:::proof "unified-reuse-closure-demand-bound" (uses := "unified-reuse-closure-count-zero")
A reference in the row rules out zero multiplicity. One unit thus
suffices to cover the persistent case.
:::

:::definition "unified-reuse-closure-retain-counts" (parent := "execution") (uses := "source-runtime-model, unified-reuse-closure-retain-demand") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.RetainCounts") (autoDeps := false)
For every address mentioned in the row, look up the first matching
cell in the initial heap. If it is live, require that adding the
specified number of increments to its count fits in 32 bits.
:::

:::theorem "unified-reuse-closure-retention-counts" (parent := "execution") (uses := "source-runtime-model, unified-reuse-closure-retain-counts") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.closureRetainCapacity_of_counts") (autoDeps := false)
The initial count bound suffices for the W6 retention premise
at every successful prefix. The rest of the row may still fail.
:::

:::proof "unified-reuse-closure-retention-counts" (uses := "unified-reuse-closure-exact-count")
Read the lookup formula backwards to recover the initial live cell.
For an ordinary cell, the earlier references and this one together
fit within the total multiplicity. On a persistent cell every check
sees the same count.
:::

:::theorem "unified-reuse-closure-retention-exact" (parent := "execution") (uses := "source-runtime-model, unified-reuse-closure-retain-counts") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.closureRetainCapacity_iff_counts") (autoDeps := false)
If retaining the entire row succeeds, the W6 prefix condition
is equivalent to the initial count bound. A missing reference can
otherwise stop the fold before it reaches a later full cell.
:::

:::proof "unified-reuse-closure-retention-exact" (uses := "unified-reuse-closure-retention-counts, unified-reuse-closure-exact-count, unified-reuse-closure-count-zero")
For necessity, split the row at the last occurrence of the address.
Success supplies a successful prefix, and no further references
remain in the suffix. The bound at this step covers the full demand.
The prefix argument gives sufficiency.
:::

:::theorem "unified-reuse-closure-retain-iff" (parent := "execution") (uses := "source-runtime-model") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.retainFold_iff") (autoDeps := false)
Retaining a row succeeds exactly when every heap address it mentions
is live in the initial heap. Repetition can increase reference counts
without changing this test.
:::

:::proof "unified-reuse-closure-retain-iff"
A single retain checks liveness at its address and preserves the set
of live addresses. Induct on the row. In the reverse direction, a
successful scan supplies each lookup before the corresponding retain.
:::

:::theorem "unified-reuse-closure-take" (parent := "execution") (uses := "source-runtime-model") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.takeClosureApplication_iff") (autoDeps := false)
A live closure can be consumed exactly when it is persistent, has one
owner, or has several owners and every heap capture is live. This is
a condition on the take itself. Reading the result later can still fail.
:::

:::proof "unified-reuse-closure-take" (uses := "unified-reuse-closure-retain-iff")
A persistent closure needs no update. An ordinary closure with no
owner faults. An exclusive take frees the parent and transfers the row.
Only a shared ordinary take scans it. Decrementing that parent preserves
liveness at every location, including the parent itself.
:::

:::theorem "unified-reuse-closure-ready" (parent := "execution") (uses := "source-runtime-model, closure-origin-room") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.closureApplication_ready") (autoDeps := false)
Suppose a live closure is owned or persistent. A shared ordinary
closure needs live heap captures. Given room after the parent
decrement, source consumption succeeds and the matcher has
retention capacity after that decrement.
:::

:::proof "unified-reuse-closure-ready" (uses := "unified-reuse-closure-take, closure-origin-capacity")
Use the exact take criterion for source consumption. Apply the capture
bound at the parent update to justify the matcher's static condition.
:::

:::theorem "unified-reuse-closure-table-membership" (parent := "execution") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.partialApply_mem_tables") (autoDeps := false)
Each partial-application operation in the compiler's runtime operations
contributes its function name and capture descriptor to the respective
first-use tables.
:::

:::proof "unified-reuse-closure-table-membership"
Induct over the collecting folds. An insertion preserves previous members
and makes the current key available even when it was already present.
:::

:::theorem "unified-reuse-closure-table-ids" (parent := "execution") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.closureIds_of_membership") (autoDeps := false)
If the target and capture descriptor are present and each table has at
most two to the power 32 entries, both checked ID computations succeed.
:::

:::proof "unified-reuse-closure-table-ids"
The first matching index is strictly below the table size. Thus even a
table with exactly two to the power 32 entries has representable indices.
:::

:::theorem "unified-reuse-closure-table-inverse" (parent := "execution") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.targetLookupOfId, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.descriptorLookupOfId") (autoDeps := false)
Whenever the checked target or descriptor ID computation succeeds,
looking up that ID returns the original name or descriptor. The whole
table need not fit in the index space.
:::

:::proof "unified-reuse-closure-table-inverse"
The successful search identifies a matching element at an in-bounds
index. The checked conversion preserves that index exactly.
:::

:::theorem "unified-reuse-closure-operation-ids" (parent := "execution") (uses := "concrete-runtime-relation") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.closureIds_of_operation") (autoDeps := false)
Suppose the witness carries the compiler's first-use tables and their
indices fit in 32 bits. A partial application in the runtime operation
list has both a target ID and a capture descriptor ID.
:::

:::proof "unified-reuse-closure-operation-ids" (uses := "unified-reuse-closure-table-membership, unified-reuse-closure-table-ids")
Obtain both membership facts from the operation, rewrite through the
installed tables and apply the checked index bound.
:::

:::theorem "unified-reuse-closure-arity" (parent := "execution") (uses := "concrete-runtime-relation") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.closureArity_fits") (autoDeps := false)
The arity of a mapped live closure in a related runtime fits in 32 bits.
:::

:::proof "unified-reuse-closure-arity"
The concrete heap relation supplies a closure whose metadata decodes
successfully. Its arity is read from a 32-bit header field.
:::

:::theorem "unified-reuse-closure-prefix-alignment" (parent := "execution") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.closurePrefix_bind_aligned") (autoDeps := false)
Suppose closure allocation descriptors are aligned with the program ABI.
For a known declaration with known parameter kinds, binding a new closure
with a strict prefix of those kinds preserves alignment.
:::

:::proof "unified-reuse-closure-prefix-alignment"
A strict prefix has the requested length. Each ABI kind refines itself,
so the new descriptor satisfies the declaration's prefix condition.
The witness update preserves the invariant for all other addresses.
:::

:::theorem "unified-reuse-closure-underapplication-dispatch" (parent := "execution") (uses := "concrete-runtime-relation") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.compiledUnderapplication_dispatch") (autoDeps := false)
Consider a nonempty closure application in a supported function whose
let value compiles and adapts. Assume related locals, a valid result slot,
a live source closure with a selected target, and ABI-aligned closure
allocations. The arguments refine the next parameter slice and leave at
least one parameter unfilled. Assume successful source consumption, capacity
for shared retention, a heap-capable result, successful
target and combined descriptor resolution, and the allocation charge plus
a reserve.

The compiled let simulates the source call for every continuation. It binds
the fresh closure containing the old captures followed by the evaluated
arguments. The resulting execution state retains the reserve, extends the
witness, preserves existing header capacities and maintains ABI alignment
for the next application. The caller has the same number of local
slots, counting both parameters and declared locals.
:::

:::proof "unified-reuse-closure-underapplication-dispatch" (uses := "unified-reuse-closure-underapplication-match, unified-reuse-closure-consumption, unified-reuse-closure-underapplication-arguments, unified-reuse-closure-arity, unified-reuse-closure-prefix-alignment, unified-reuse-closure-call-three, unified-reuse-closure-table-inverse")
The compiler and adapter recover the candidate chain. Resolve the closure
local and identify the first matching branch. Its recorded successor is the
store after closure consumption. Use the snapshot and name uniqueness to
recover the target declaration and the capture ABI. Execute the combined
argument prefix and the resolved partial-application import in that store.
The live header gives the arity bound. The exact witness update binds the
combined parameter prefix, preserving alignment.

The source stages the application, allocates the larger closure and resumes
the binding frame. On the Wasm side, the branch writes the local, the
dispatch reloads it and the enclosing let writes the same value again.
Fallthrough through the earlier branches preserves the continuation's
stack tail. The successful write preserves the lengths of both local
arrays. These steps establish `CallLetStepSimulates`.
:::

:::theorem "unified-reuse-closure-compiled-site" (parent := "execution") (uses := "source-runtime-model") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.closureSite_of_compile") (autoDeps := false)
Suppose a nonempty closure application compiles, the closure lookup and
argument evaluations succeed, and the result local has the checked kind.
If the candidates belong to the program, the call has a site recording
these inputs and the exact dispatch instructions.
:::

:::proof "unified-reuse-closure-compiled-site"
Invert compilation of the variable application to recover the closure read
and compiled arguments. Identify the checked result kind and assemble the
site using the given source evaluations.
:::

:::theorem "unified-reuse-closure-selection" (parent := "execution") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.closureSelection_of_lookup") (autoDeps := false)
A declaration found by name is selected when the name passes the optional
target filter. Every selected declaration belongs to the source program.
:::

:::proof "unified-reuse-closure-selection"
In the unrestricted case the table is the declaration array. In the
restricted case membership requires the declaration and a successful
name test. The lookup identifies the declaration's name.
:::

:::definition "closure-remaining-arity" (parent := "execution") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.remainingArity, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.findRemainingArity?, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ExtendsArity") (autoDeps := false)
Subtract the number of fixed positions from the arity of a known
closure. A missing receiver has no remaining arity. One table extends
another for this check if every known receiver still has the same
remaining arity. The names of the targets may differ.
:::

:::theorem "closure-flow-arity" (parent := "execution") (uses := "closure-remaining-arity") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.closureApplicationSafe_fvar_iff_remainingArity, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.closureFlowSafeCode_mono") (autoDeps := false)
The local application check succeeds exactly when the receiver is known
and the number of arguments fits within its remaining arity. The empty
row copies a known receiver. Extending the table in this sense preserves
a successful check of any code body.
:::

:::proof "closure-flow-arity"
For a nonempty row the bound is equivalent to comparing the combined
length with the original arity. A strict application subtracts the
supplied length. A saturated application clears the result binding.
Induct over the code, updating both tables at each let. Remove shadowed
parameters inside a join and use the original tables in its continuation.
Check each case alternative. Count operations preserve the tables.
:::

:::theorem "unified-reuse-closure-flow-step" (parent := "execution") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.closureFlow_step_fvar, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.closureFlow_step") (autoDeps := false)
At a nonempty application accepted by closure flow, the number of fixed
parameters plus the new arguments cannot exceed the recorded arity.
Underapplication records the increased count at the result variable.
Saturation removes any old shape there. The continuation passes the
check with this update.
:::

:::proof "unified-reuse-closure-flow-step" (uses := "closure-flow-arity")
Read the remaining arity at the let and recover the exact shape from
the same lookup. Compilation
preserves the number of arguments. Evaluate the two possible updates,
including removal of any shadowed entry.
:::

:::theorem "unified-reuse-closure-pap-shape" (parent := "execution") (uses := "source-runtime-model") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.closurePap_shape") (autoDeps := false)
For a known declaration and strictly fewer arguments than parameters,
successful evaluation of the arguments gives a closure shape whose name,
arity and capture count agree with the new semantic cell.
:::

:::proof "unified-reuse-closure-pap-shape"
Argument evaluation preserves array size. Read the freshly inserted
shape and the cell at the head of the new heap.
:::

:::theorem "unified-reuse-closure-pap-call" (parent := "execution") (uses := "source-runtime-model") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.papCall_shape") (autoDeps := false)
Consider a closure creation followed immediately by a nonempty call of
the bound variable. Suppose the declaration is selected by the optional
filter, its parameter kinds are known, the arguments evaluate, closure flow
accepts the lets and the call compiles with a matching result slot.

The call site reads the new cell. If arguments remain unsupplied, the next
shape records the length of the concatenated captures. Otherwise the arity
is met exactly and the result has no tracked closure shape.
:::

:::proof "unified-reuse-closure-pap-call" (uses := "unified-reuse-closure-compiled-site, unified-reuse-closure-selection, unified-reuse-closure-flow-step, unified-reuse-closure-pap-shape")
Use the declaration lookup to establish selection. Invert compilation
with the binding of the newly allocated address. The creation step supplies
the exact shape used by the application check. The declaration's parameter
kinds preserve arity, and the compiled and evaluated argument arrays have
the same length.
:::

:::theorem "unified-reuse-closure-lower-tables" (parent := "execution") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.closureTables_of_lower") (autoDeps := false)
Successful lowering collects runtime operations from the emitted functions.
It builds both closure tables from that very array, including when a target
filter restricts dispatch.
:::

:::proof "unified-reuse-closure-lower-tables"
Follow the successful branches of the production lowering function through
validation and import construction. Read the fields of the returned module.
:::

:::theorem "unified-reuse-closure-import-origin" (parent := "execution") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.runtimeOperation_of_callIndex") (autoDeps := false)
In an ordinarily lowered module, a resolved runtime call names an operation
collected from the emitted functions.
:::

:::proof "unified-reuse-closure-import-origin"
Locate the import at the resolved index. Runtime imports come from indexing
the collected operations. The external imports appended to them have a
different target and cannot account for this call.
:::

:::theorem "unified-reuse-closure-table-sizes" (parent := "execution") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.closureTableSizes_le") (autoDeps := false)
Neither closure table has more entries than the runtime operation array.
:::

:::proof "unified-reuse-closure-table-sizes"
Each step of either collecting fold pushes at most one entry. Both folds
start from an empty table.
:::

:::theorem "unified-reuse-closure-static-call" (parent := "execution") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.underapplication_callIndex") (autoDeps := false)
For a compiled and adapted closure let, take a selected declaration with
known parameter kinds, a strict underapplication, refining argument kinds
and a heap-capable result. Given the result slot, the partial application
has a call index for the combined capture descriptor.
:::

:::proof "unified-reuse-closure-static-call" (uses := "unified-reuse-closure-underapplication-candidate")
Find the emitted candidate among the adapter rows. Its adapted body ends
in the partial-application call and the result write. Inverting adaptation
of this suffix recovers the import index without running the matcher.
:::

:::theorem "unified-reuse-closure-take-frame" (parent := "execution") (uses := "source-runtime-model") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.closureTake_frame") (autoDeps := false)
Consuming a closure leaves the allocation cursor unchanged. Away from the
parent, every live cell stays live with the same object and persistence
flag, and its reference count cannot decrease.
:::

:::proof "unified-reuse-closure-take-frame" (uses := "unified-reuse-closure-shared-count")
Read the allocation cursor from the unchanged fields. Away from the
parent the only possible change is an increase in the count.
:::

:::definition "unified-reuse-closure-retains-location" (parent := "execution") (uses := "source-runtime-model") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.retainsLocation") (autoDeps := false)
A value contributes to the retain count of an address exactly when
it is an object reference to that address. Erased values, tagged
objects and reuse tokens contribute nothing.
:::

:::theorem "unified-reuse-closure-exact-count" (parent := "execution") (uses := "source-runtime-model, unified-reuse-closure-retains-location") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.retainFold_effect") (autoDeps := false)
A successful sequence of retains changes only the heap. At each
location the first matching ordinary cell gains one reference per
occurrence of its address. Persistent cells stay unchanged and missing
locations stay missing. This holds even if a key occurs twice in the heap.
:::

:::proof "unified-reuse-closure-exact-count"
A single retain either leaves the state alone or replaces the first
cell at the retained address. Compose these updates by induction on
the list. Erased values and tagged objects contribute zero.
:::

:::theorem "unified-reuse-closure-shared-count" (parent := "execution") (uses := "source-runtime-model, unified-reuse-closure-retains-location") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.closureTake_effect") (autoDeps := false)
Taking a closure preserves every field outside the heap. A persistent
parent leaves all lookups unchanged. An exclusive parent becomes dead
at count zero and its children keep their counts. For a shared parent,
subtract one from its count before retaining the captures. Each ordinary
cell then gains its multiplicity, including the parent if it occurs
among the captures.
:::

:::proof "unified-reuse-closure-shared-count" (uses := "closure-origin-take, unified-reuse-closure-exact-count")
Recover the live parent and its ownership branch from the successful
take. Either write changes only the first matching cell. In the
shared case apply the retain formula to the heap after the decrement.
:::

:::theorem "unified-reuse-closure-reuse-alignment" (parent := "execution") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.closureReuse_aligned") (autoDeps := false)
Binding a constructor and then rebinding constructors any finite number of
times preserves closure ABI alignment and leaves both module tables intact.
:::

:::proof "unified-reuse-closure-reuse-alignment"
Each pushed constructor descriptor is a non-closure entry. Apply the
alignment rule at the initial binding and induct over the rebinding list.
:::

:::theorem "unified-reuse-closure-enlarged-ready" (parent := "execution") (uses := "source-runtime-model, unified-reuse-closure-retain-counts") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.enlargedClosure_ready") (autoDeps := false)
Suppose the combined row excludes the allocation address and satisfies
the initial count bounds. The enlarged closure can be consumed and
meets the matcher's retention condition, even with dead captures.
:::

:::proof "unified-reuse-closure-enlarged-ready" (uses := "unified-reuse-closure-pap-fresh, unified-reuse-closure-ready")
The new closure has one owner. It transfers its captures without
retaining them. Transport the count bound to its allocation heap.
:::

:::theorem "unified-reuse-closure-generated-dispatch" (parent := "execution") (uses := "concrete-runtime-relation, closure-origin-room") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.generatedUnderapplication_dispatch") (autoDeps := false)
Consider the compiled underapplied let with a selected target, compatible
arguments, a heap-capable result, aligned closure descriptors, related
locals and sufficient allocation budget. Assume the runtime carries the
generated tables and there are at most two to the power 32 runtime operations.
Assume a successful source take. The captured addresses have room
after the parent decrement.
An ordinary address needs space for each occurrence. All occurrences
of a persistent address share the same check for one free count.

The call simulates the source let for every continuation. Consumption
leaves the cursor in place for the new closure. Every address in the
combined row predates that allocation. The resulting witness
retains the generated tables and ABI alignment. The total number of
caller slots is unchanged.
:::

:::proof "unified-reuse-closure-generated-dispatch" (uses := "closure-origin-capture-addresses, closure-origin-older, closure-origin-take, closure-origin-capacity, unified-reuse-closure-take-frame, unified-reuse-closure-static-call, unified-reuse-closure-import-origin, unified-reuse-closure-lower-tables, unified-reuse-closure-table-sizes, unified-reuse-closure-operation-ids, unified-reuse-closure-underapplication-dispatch")
Recover the call index from the adapted branch and trace its import back
to the collected operations. Lowering supplies both first-use tables,
and their size bounds make the two IDs representable. Invert the given
take to recover the live parent and its capture row. The room bound
gives the matcher its capacity. Decode the stored row and use the
caller's locals for the new arguments. Both rows name earlier cells.
Apply the compiled let theorem and transport the table equalities
through the witness extension.
:::

:::theorem "unified-reuse-closure-pap-source" (parent := "execution") (uses := "source-runtime-model") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.papSource_step") (autoDeps := false)
When a source PAP let supplies fewer arguments than a known declaration's
arity and evaluation succeeds, it allocates the closure, binds its address
and enters the continuation.
:::

:::proof "unified-reuse-closure-pap-source" (uses := "unified-reuse-closure-pap-one")
Use the single allocation transition as the source path for the let.
:::

:::theorem "unified-reuse-closure-pap-compile" (parent := "execution") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.papCompile_invert") (autoDeps := false)
Successful compilation of a PAP let identifies the target declaration,
the result kind and a strict prefix of arguments. The emitted code ends
with the partial-application import for exactly those fields.
:::

:::proof "unified-reuse-closure-pap-compile"
Invert the successful compiler branches for the result, declaration,
arity guard and partial argument compilation.
:::

:::theorem "unified-reuse-closure-pap-parameters" (parent := "execution") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.papParameters_of_partial") (autoDeps := false)
Successful partial argument compilation determines the target parameter
kinds. The checked and optional classifiers agree on the entire row,
whose size is the declaration arity.
:::

:::proof "unified-reuse-closure-pap-parameters"
Relate the classifiers on a single parameter, including erased parameters.
Lift this agreement through the array traversal and recover its length.
:::

:::theorem "unified-reuse-closure-pap-arguments" (parent := "execution") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.papArguments_regular") (autoDeps := false)
If each captured parameter has a non-void ABI kind, successful partial
argument compilation emits the same code and kinds as ordinary argument
compilation. Unfilled parameters may still be void.
:::

:::proof "unified-reuse-closure-pap-arguments" (uses := "unified-reuse-closure-void-fold")
Every fixed parameter has a non-void kind. The condition on literal
erased operands therefore holds for the entire prefix.
:::

:::theorem "unified-reuse-closure-pap-adapt" (parent := "execution") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.papAdapt_invert") (autoDeps := false)
When adaptation succeeds on an instruction list ending in a runtime call,
the prefix adapts separately and the final call has a resolved index.
:::

:::proof "unified-reuse-closure-pap-adapt"
Split adaptation over append and invert the singleton runtime call.
:::

:::theorem "unified-reuse-closure-operation-count" (parent := "execution") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.runtimeOperations_le_imports") (autoDeps := false)
The number of runtime operations in an ordinarily lowered module is at
most the number of imports.
:::

:::proof "unified-reuse-closure-operation-count" (uses := "unified-reuse-closure-lower-tables")
Each collected operation contributes one runtime import. External imports
are appended to this array.
:::

:::theorem "unified-reuse-closure-pap-ids" (parent := "execution") (uses := "concrete-runtime-relation") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.papIds_of_call") (autoDeps := false)
A resolved partial-application call in an ordinarily lowered module has
both checked IDs when the generated tables are installed and the import
array has at most two to the power 32 entries.
:::

:::proof "unified-reuse-closure-pap-ids" (uses := "unified-reuse-closure-lower-tables, unified-reuse-closure-import-origin, unified-reuse-closure-table-sizes, unified-reuse-closure-operation-count, unified-reuse-closure-operation-ids")
Trace the call to its collected operation. Bound the two closure tables by
the operation count, then by the import count. Apply the operation ID theorem.
:::

:::theorem "unified-reuse-closure-pap-slot" (parent := "execution") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.papResult_slot") (autoDeps := false)
With the compiler's local layout and a matching frame length, the result
slot is in bounds. Writing any closure address there preserves the total
number of parameter and local slots.
:::

:::proof "unified-reuse-closure-pap-slot"
Local alignment gives the index and kind. Bound the index by the binding
list length and use preservation of both lengths under a local write.
:::

:::theorem "unified-reuse-closure-pap-wp" (parent := "execution") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.papBody_wp") (autoDeps := false)
Suppose a compiled argument prefix assembles the physical arguments,
the resolved partial application returns a word, and the result write
succeeds. A proof of the continuation from the updated state yields a
proof of the whole Wasm sequence for any stack tail.
:::

:::proof "unified-reuse-closure-pap-wp"
The import index determines its contract. Successful decoding shows that
the descriptor length matches the argument count. Compose assembly,
the host call and the result write.
:::

:::theorem "unified-reuse-closure-pap-dispatch" (parent := "execution") (uses := "concrete-runtime-relation") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.compiledPap_dispatch") (autoDeps := false)
Consider a compiled and adapted PAP let with a known target, representable
arity, non-void captured parameters, refining capture kinds and a heap-capable
result. Assume related locals of the right length, an aligned witness,
installed tables, a representable import index range and enough space
for the closure and continuation.

The source and Wasm lets bind the same fresh closure under the extended
witness. The new state preserves ABI alignment, header capacities and
the continuation's allocation reserve.
:::

:::proof "unified-reuse-closure-pap-dispatch" (uses := "unified-reuse-closure-pap-operands-regular, unified-reuse-closure-pap-dispatch-via")
The non-void prefix realizes the required operands with the original
arguments. Apply the general compiled PAP theorem with that witness.
:::

:::theorem "unified-reuse-closure-pap-initial" (parent := "execution") (uses := "concrete-runtime-relation") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.papInitial_state") (autoDeps := false)
When the requested reserve fits above the heap base, the module's initial
store and witness establish the execution state and closure ABI alignment,
including for nonempty generated tables.
:::

:::proof "unified-reuse-closure-pap-initial"
Use the runtime relation for declared globals. The initial heap has no
allocated descriptors. The host and witness install the same tables.
:::

:::theorem "unified-reuse-closure-pap-entry" (parent := "execution") (uses := "concrete-runtime-relation") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.papEntry_ready") (autoDeps := false)
At module entry with a fitting reserve and related locals, successfully
evaluated arguments contain no heap references. In particular the
capture liveness and per-reference count requirements are vacuous there.
:::

:::proof "unified-reuse-closure-pap-entry" (uses := "unified-reuse-closure-pap-initial, closure-origin-emptycapture")
Obtain the initial state and alignment, then apply the empty-heap
argument bound to the evaluated captures in that state.
:::

:::theorem "unified-reuse-closure-live-count" (parent := "execution") (uses := "concrete-heap-relation") (lean := "FirBlueprint.Targets.UnifiedFragment.liveCount_fits") (autoDeps := false)
A live heap cell has a count below two to the power 32 whenever the
semantic and concrete heaps are related. No globals or entry state are
required.
:::

:::proof "unified-reuse-closure-live-count"
Map the cell to the concrete heap. In each live representation, the count
is the decoded 32-bit header field.
:::

:::theorem "unified-reuse-closure-cursor-empty" (parent := "execution") (uses := "concrete-heap-relation") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.heapNext_empty") (autoDeps := false)
A represented heap has no cell at its allocation cursor.
:::

:::proof "unified-reuse-closure-cursor-empty"
Every successful lookup, including one for a dead cell, has an
address strictly below that cursor.
:::

:::theorem "unified-reuse-closure-pap-fresh" (parent := "execution") (uses := "source-runtime-model, unified-reuse-closure-retain-counts, closure-origin-room") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.papFresh_captures") (autoDeps := false)
Assume the row excludes the allocation address and satisfies the
retention bound. Allocating the PAP and editing only its header
preserves the bound. If the row was live, it stays live.
:::

:::proof "unified-reuse-closure-pap-fresh" (uses := "unified-reuse-closure-rc-transport, unified-reuse-closure-retain-demand")
Each referenced cell keeps the same lookup through allocation and
the header edits. Transport the count inequality with the cell,
including its persistence flag. No reference uses the parent credit.
:::

:::theorem "unified-reuse-closure-pap-exclusive" (parent := "execution") (uses := "source-runtime-model") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.papExclusive_take") (autoDeps := false)
Immediately consuming a freshly allocated closure leaves its cell dead
with count zero. The cursor stays advanced by one and every other lookup
is unchanged.
:::

:::proof "unified-reuse-closure-pap-exclusive"
The inserted cell has one owner and is not persistent. Evaluate exclusive
consumption at the head of the heap, where no retain fold runs.
:::

:::theorem "unified-reuse-closure-pap-underapply" (parent := "execution") (uses := "concrete-runtime-relation, unified-reuse-closure-retain-counts") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.compiledPap_then_underapply") (autoDeps := false)
Follow a compiled PAP let immediately by a nonempty call of its result.
Assume the PAP conditions, a selected target, refining new arguments,
strict underapplication, a heap-capable call result and space for both
closures plus the continuation. Before allocation, require the retention
bound for the live cells referenced by captures. Some addresses may
already be dead. The code after the two bindings is arbitrary.

The first cell ends dead. The next address contains the larger closure
with the old captures followed by the new arguments. The cursor advances
twice. The source reaches the continuation with both bindings, and the
Wasm proof transports its weakest precondition across both local writes.
:::

:::proof "unified-reuse-closure-pap-underapply" (uses := "unified-reuse-closure-pap-dispatch, unified-reuse-closure-selection, unified-reuse-closure-compiled-site, unified-reuse-closure-operation-count, unified-reuse-closure-pap-slot, unified-reuse-closure-generated-dispatch, unified-reuse-closure-pap-exclusive, closure-origin-older")
Use the PAP simulation to obtain the updated locals and aligned witness.
Recover the selected site. Every captured address predates the
allocation, so its lookup and count bound are unchanged. An exclusive
take transfers the captures without retaining them. Use this take to
execute the generated call. Compose both source traces, both Wasm let rules
and the two transports of existing header capacities.
:::

:::theorem "unified-reuse-closure-pap-one" (parent := "execution") (uses := "source-runtime-model") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.papSource_one") (autoDeps := false)
A partial application with a known target, successful argument evaluation
and fewer captures than parameters takes one source step.
:::

:::proof "unified-reuse-closure-pap-one"
The interpreter allocates at the current cursor and writes the new
reference into the let binding in the same transition.
:::

:::theorem "unified-reuse-closure-call-three" (parent := "execution") (uses := "source-runtime-model") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.underapplicationSource_three") (autoDeps := false)
A nonempty application that leaves parameters unfilled takes three
source steps when the closure lookup, argument evaluation and consumption
succeed for the selected declaration. The surrounding join environment
and frame stack are restored.
:::

:::proof "unified-reuse-closure-call-three"
Stage the invocation with a bind frame. Consume the closure and allocate
its replacement with the combined arguments. Pop the frame to resume
the continuation.
:::

:::theorem "unified-reuse-closure-void-criterion" (parent := "execution") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.papVoid_iff") (autoDeps := false)
At a void parameter, successful partial argument compilation emits
an erased zero. Ordinary argument compilation gives precisely this
instruction and kind if and only if the argument is literally erased.
:::

:::proof "unified-reuse-closure-void-criterion"
Inspect the parameter check and then the argument constructors.
An ordinary local read emits a different instruction.
:::

:::theorem "unified-reuse-closure-void-fold" (parent := "execution") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.papArguments_erasedSafe") (autoDeps := false)
Suppose a successful partial argument fold has a checked parameter row
of the declared length and the fixed prefix fits. If every void parameter
in that prefix receives a literal erased argument, ordinary argument
compilation produces the same code and kinds.
:::

:::proof "unified-reuse-closure-void-fold"
At each position check the parameter kind. A void slot already contains
the canonical operand. Otherwise the partial compiler keeps the ordinary
operand. Induct through the zipped rows with the same accumulator.
:::

:::theorem "unified-reuse-closure-void-read" (parent := "execution") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.mapM_normalizePapArgs") (autoDeps := false)
Pair equal-length parameter and argument rows. If each argument at
a void slot gives the same read as an erased literal, normalizing
those slots preserves the ordered sequence of reads. This applies
both to evaluation and to kind lookup.
:::

:::proof "unified-reuse-closure-void-read"
Read the paired operands before and after normalization. At every
position the two reads agree. Sequencing these identical lists in a
lawful monad gives the same result.
:::

:::theorem "unified-reuse-closure-void-eval" (parent := "execution") (uses := "source-runtime-model") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.papVoid_eval_normalize") (autoDeps := false)
For rows of equal length, replacing void arguments by literal erased
arguments preserves evaluation if those arguments already evaluate to
the erased value.
:::

:::proof "unified-reuse-closure-void-eval" (uses := "unified-reuse-closure-void-read")
Use source evaluation as the read. Evaluating the erased literal
gives the erased value in every environment.
:::

:::theorem "unified-reuse-closure-void-canonical" (parent := "execution") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.papVoid_normalize_erased") (autoDeps := false)
Every void parameter paired with a normalized argument has a literal
erased operand.
:::

:::proof "unified-reuse-closure-void-canonical"
Follow the zipped pairs through the map that tests parameter kinds.
:::

:::theorem "unified-reuse-closure-void-compile" (parent := "execution") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.papVoid_compile_normalize") (autoDeps := false)
Canonicalizing the void arguments of a successfully compiled partial
application preserves all its instructions and capture kinds.
:::

:::proof "unified-reuse-closure-void-compile"
Success bounds the fixed prefix, so the normalized row has the original
length. At a void parameter the compiler already emits the canonical
lane. Transport the successful fold one pair at a time.
:::

:::theorem "unified-reuse-closure-void-normalized" (parent := "execution") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.normalized_compile_args") (autoDeps := false)
When the prefix fits and partial application compiles, ordinary
compilation of the normalized row reproduces the emitted instructions
and capture kinds.
:::

:::proof "unified-reuse-closure-void-normalized" (uses := "unified-reuse-closure-pap-parameters, unified-reuse-closure-void-compile, unified-reuse-closure-void-canonical, unified-reuse-closure-void-fold")
Recover the checked parameter row. Normalization preserves its fixed
prefix length and the partial compilation. Each void slot now holds
a literal erased operand, so ordinary compilation agrees.
:::

:::theorem "unified-reuse-closure-pap-operands-regular" (parent := "execution") (uses := "source-runtime-model") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.papOperands_regular") (autoDeps := false)
A non-void fixed prefix that evaluates successfully and compiles as
ordinary arguments supplies the operand row for PAP simulation.
:::

:::proof "unified-reuse-closure-pap-operands-regular" (uses := "unified-reuse-closure-pap-parameters, unified-reuse-closure-pap-arguments")
Recover the checked parameters from the partial fold. Agreement of
the two compilers lets the original arguments witness the row.
:::

:::theorem "unified-reuse-closure-pap-operands-void" (parent := "execution") (uses := "source-runtime-model") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.papOperands_void") (autoDeps := false)
Suppose the fixed arguments compile for partial application and evaluate
successfully. If each argument in a void position evaluates to the erased
value, a row of ordinary arguments produces the emitted instructions,
capture kinds and source values. This includes variables in void slots.
:::

:::proof "unified-reuse-closure-pap-operands-void" (uses := "unified-reuse-closure-void-eval, unified-reuse-closure-void-normalized")
Use the normalized row as the witness. It evaluates to the original
captures and compiles as ordinary arguments to the required code.
:::

:::theorem "unified-reuse-closure-pap-allocation" (parent := "execution") (uses := "concrete-runtime-relation") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.compiledPap_allocation") (autoDeps := false)
Suppose ordinary operands realize the emitted capture arguments and
evaluate to the original captures. Given the checked target, arity,
kind refinement, destination local, installed tables and allocation
budget, executing the binding preserves the remaining reserve, ABI
alignment and old header capacities. The word returned by the host is
the one stored in the destination and used to extend the witness.
:::

:::proof "unified-reuse-closure-pap-allocation" (uses := "unified-reuse-closure-pap-source, unified-reuse-closure-pap-compile, unified-reuse-closure-pap-parameters, unified-reuse-closure-pap-adapt, unified-reuse-closure-pap-ids, unified-reuse-closure-pap-frame, unified-reuse-closure-pap-slot, unified-reuse-closure-pap-wp, unified-reuse-closure-table-inverse")
Recover the compiler's partial row and the adapted import. Use the
witness row to assemble physical operands. Resolve both table indices,
allocate the closure and extend the witness. Pair the source step with
the Wasm call and write at the recovered local index.
:::

:::theorem "unified-reuse-closure-pap-dispatch-via" (parent := "execution") (uses := "concrete-runtime-relation") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.compiledPap_dispatch_via") (autoDeps := false)
The compiled PAP let preserves the execution state, allocation reserve,
ABI alignment and existing header capacities whenever an ordinary operand
row realizes the emitted partial arguments and evaluates to the original
captures. The same target, arity, refinement, result slot, installed table
and space conditions as for a non-void prefix apply.
:::

:::proof "unified-reuse-closure-pap-dispatch-via" (uses := "unified-reuse-closure-pap-allocation")
Retain the new frame and the continuation simulation from the allocation
theorem. The client need not name the address or the individual local write.
:::

:::theorem "unified-reuse-closure-rc-inc-cell" (parent := "execution") (uses := "source-runtime-model") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.rcInc_cell") (autoDeps := false)
Incrementing a live nonpersistent cell adds the requested amount to its
count and preserves the allocation cursor and every other lookup.
:::

:::proof "unified-reuse-closure-rc-inc-cell"
Reduce the checked heap increment to an update at the known location.
:::

:::theorem "unified-reuse-closure-rc-inc-fits" (parent := "execution") (uses := "source-runtime-model") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.rcInc_fits") (autoDeps := false)
A bound on the new count at the known cell discharges the increment's
capacity condition for that heap reference.
:::

:::proof "unified-reuse-closure-rc-inc-fits"
The reference fixes the location and uniqueness of lookup fixes the cell.
:::

:::theorem "unified-reuse-closure-rc-dec-cell" (parent := "execution") (uses := "source-runtime-model") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.rcDec_cell") (autoDeps := false)
A checked decrement strictly smaller than the count of a live
nonpersistent cell subtracts its amount, preserving the allocation
cursor and every other lookup.
:::

:::proof "unified-reuse-closure-rc-dec-cell"
Induct on the amount. Each executed unit starts above one, so the
interpreter updates the count without releasing the cell.
:::

:::theorem "unified-reuse-closure-rc-release" (parent := "execution") (uses := "source-runtime-model") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.rcDec_release") (autoDeps := false)
For a live nonpersistent closure with positive count and no heap
references in its captures, decrementing by its full count leaves a dead
cell with count zero. The cursor and all other lookups are unchanged.
:::

:::proof "unified-reuse-closure-rc-release" (uses := "unified-reuse-closure-rc-dec-cell")
Decrement to one, then process the final release. Traversing the
captures performs no recursive heap releases.
:::

:::theorem "unified-reuse-closure-rc-source-prefix" (parent := "execution") (uses := "source-runtime-model") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.incPrefix_steps") (autoDeps := false)
On a live nonpersistent cell the source interpreter can execute a list
of increments in one transition per instruction, with arbitrary joins,
call frames and external implementation. It adds the sum to the count
and preserves all other locations, globals, world, trace and cursor.
:::

:::proof "unified-reuse-closure-rc-source-prefix"
Induct on the list and compose the heap updates. The source count
is a natural number, so this calculation needs no machine word bound.
:::

:::theorem "unified-reuse-closure-rc-inc-effect" (parent := "execution") (uses := "concrete-runtime-relation") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.rcInc_effect") (autoDeps := false)
Given a successful source increment within the count bound and a
related object operand, an adapted checked increment simulates that
effect and preserves execution state, header capacities and adaptation
of the continuation.
:::

:::proof "unified-reuse-closure-rc-inc-effect"
Recover the local and import indices from adaptation. Apply the resolved
increment contract and transport the heap part of the execution state.
:::

:::theorem "unified-reuse-closure-rc-dec-effect" (parent := "execution") (uses := "concrete-runtime-relation") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.rcDec_effect") (autoDeps := false)
Given a successful source decrement and a related object operand, an
adapted checked decrement simulates that effect and preserves execution
state, header capacities and adaptation of the continuation.
:::

:::proof "unified-reuse-closure-rc-dec-effect"
Invert adaptation, use the resolved decrement contract and transport
the execution state through the heap change.
:::

:::theorem "unified-reuse-closure-rc-flow" (parent := "execution") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.rcFlow_eq") (autoDeps := false)
Prefixing a continuation with any sequence of checked increments and
decrements on one variable leaves the compiler's closure shape test
unchanged.
:::

:::proof "unified-reuse-closure-rc-flow"
The shape analysis passes the same environment through both instructions.
Induct over the prefix.
:::

:::theorem "unified-reuse-closure-rc-trace" (parent := "execution") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.rcImport_trace") (autoDeps := false)
Adaptation of the sequence recovers one local index, a resolved runtime
call index for each operation and the adapted continuation. The emitted
prefix alternates reads of this local with the corresponding calls.
:::

:::proof "unified-reuse-closure-rc-trace"
Recover the local slot once. At each instruction invert adaptation and
use uniqueness of the slot to concatenate the read and call pairs.
:::

:::theorem "unified-reuse-closure-rc-split" (parent := "execution") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.rcBalance_append") (autoDeps := false)
Checking two concatenated sequences gives the result of checking the
first, then checking the second from the surviving count. Any failure
in the first sequence persists.
:::

:::proof "unified-reuse-closure-rc-split"
Induct on the first sequence and split on the guard at its head.
:::

:::theorem "unified-reuse-closure-rc-accounting" (parent := "execution") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.rcBalance_accounting") (autoDeps := false)
Starting with a positive count that fits a 32-bit header, a successful
scan ends in the same range. The final count plus all decrements equals
the starting count plus all increments.
:::

:::proof "unified-reuse-closure-rc-accounting"
In each branch the successful guard preserves the range. Add the head
amount to the appropriate side of the induction equality.
:::

:::theorem "unified-reuse-closure-rc-safe" (parent := "execution") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.rcBalance_iff") (autoDeps := false)
For an initially positive representable count, the scan succeeds exactly
when every prefix leaves a mathematical count between one and the
largest unsigned 32-bit integer, inclusive.
:::

:::proof "unified-reuse-closure-rc-safe" (uses := "unified-reuse-closure-rc-split, unified-reuse-closure-rc-accounting")
Split a successful scan after any prefix and apply the accounting
identity. Conversely, the bound for a single step proves its guard.
The longer prefixes give the required bounds for the suffix.
:::

:::theorem "unified-reuse-closure-rc-simulation" (parent := "execution") (uses := "concrete-runtime-relation") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.rcPrefix_simulates") (autoDeps := false)
For an adapted sequence acting on one related live nonpersistent cell,
a successful count scan suffices to simulate the entire sequence.
Each operation costs one source transition. The final cell has the
computed count. The cursor, all other lookups, the continuation's reserve
and the existing header capacities are preserved.
:::

:::proof "unified-reuse-closure-rc-simulation" (uses := "unified-reuse-closure-rc-inc-cell, unified-reuse-closure-rc-inc-fits, unified-reuse-closure-rc-dec-cell, unified-reuse-closure-rc-inc-effect, unified-reuse-closure-rc-dec-effect")
Induct on the instructions. The guard ensures either a representable
increment or a decrement that leaves an owner. Use the matching heap
update and resolved host effect. Compose source steps forward and
transport the continuation's Wasm postcondition backward.
:::

:::definition "unified-reuse-closure-child-count" (parent := "execution") (uses := "source-runtime-model, unified-reuse-closure-retains-location") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.cellAfterTake") (autoDeps := false)
For a child of an ordinary closure, leave the cell unchanged if the
closure has one owner or the child is persistent. Otherwise add the
number of captures referring to the child to its count.
:::

:::theorem "unified-reuse-closure-rc-cells" (parent := "execution") (uses := "source-runtime-model, unified-reuse-closure-child-count") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.rcCall_cells") (autoDeps := false)
Suppose a take succeeds on an ordinary parent absent from its own
captures. It loses one reference and remains live exactly when it had
multiple owners. Every other lookup preserves absence or returns the
old cell with the count adjustment for the take. The formula includes
dead cells and uses the first matching key.
:::

:::proof "unified-reuse-closure-rc-cells" (uses := "unified-reuse-closure-shared-count, unified-reuse-closure-count-zero")
Success gives a live parent with positive count. Its multiplicity is
zero by absence. Specialize the lookup formula first at the parent
and then at every other address.
:::

:::theorem "unified-reuse-closure-rc-absent" (parent := "execution") (uses := "source-runtime-model") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.rcCapture_notCaptured_of_none") (autoDeps := false)
If every captured heap reference is live, a missing location cannot be
among the captures.
:::

:::proof "unified-reuse-closure-rc-absent"
A captured reference would give a successful lookup at that location.
:::

:::theorem "unified-reuse-closure-rc-transport" (parent := "execution") (uses := "source-runtime-model") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.rcCapture_transport") (autoDeps := false)
Editing an uncaptured address preserves a pointwise property of
the referenced cells, whether or not the whole row is live. It
also preserves liveness of the row when given.
:::

:::proof "unified-reuse-closure-rc-transport"
Each referenced location differs from the changed one. Rewrite its
lookup separately for the property and for liveness.
:::

:::theorem "unified-reuse-closure-rc-concat" (parent := "execution") (uses := "source-runtime-model") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.appendSourceSteps") (autoDeps := false)
Two consecutive source paths compose with the sum of their lengths.
:::

:::proof "unified-reuse-closure-rc-concat"
Induct on the first path, keeping its initial transition at each step.
:::

:::theorem "unified-reuse-closure-pap-rc-prefix" (parent := "execution") (uses := "concrete-runtime-relation") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.compiledPap_rc_prefix") (autoDeps := false)
For a supported caller, a strict partial application and a checked
sequence of increments and decrements reach the continuation with one
new location. Assume the operands, capture kinds, arity, tables, local
layout and memory budget meet the creation rule. The new closure has
the scheduled count, every old lookup is unchanged and the remaining
allocation budget is available to the continuation.
:::

:::proof "unified-reuse-closure-pap-rc-prefix" (uses := "unified-reuse-closure-pap-compile, unified-reuse-closure-pap-dispatch-via, unified-reuse-closure-rc-simulation, unified-reuse-closure-pap-one, unified-reuse-closure-rc-concat")
Invert the adapted binding. Successful compilation requires a strict
prefix and evaluation preserves its length. Use the creation rule and
then run the count sequence on the fresh cell. Compose the frame guarantees and
the two continuation proofs. The source takes one step for creation
and one per count operation.
:::

:::definition "unified-reuse-closure-enlarged-room" (parent := "execution") (uses := "source-runtime-model, unified-reuse-closure-child-count, unified-reuse-closure-retains-location, unified-reuse-closure-retain-demand") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.EnlargedRoom") (autoDeps := false)
Consider a fresh ordinary closure and an underapplication that
immediately allocates the next closure. Check the initial heap.
Every older reference in the combined row must be live and have room
for that row after accounting for the first take. If an argument
names the first closure itself, it must have more than one owner
just before the take. Its decremented count plus the number of such
arguments must fit the header.
:::

:::definition "unified-reuse-closure-enlarged-live" (parent := "execution") (uses := "source-runtime-model") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.EnlargedLive") (autoDeps := false)
For every older address in the combined row, require a live cell.
If the supplied arguments include the parent, require that it has
more than one owner before the first take.
:::

:::definition "unified-reuse-closure-enlarged-counts" (parent := "execution") (uses := "source-runtime-model, unified-reuse-closure-child-count, unified-reuse-closure-retains-location, unified-reuse-closure-retain-demand") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.EnlargedCounts") (autoDeps := false)
Budget only for live cells. For each older live cell, charge the
combined row after accounting for the first take. A captured parent
needs room for its occurrences only if it survives the first take.
:::

:::theorem "unified-reuse-closure-enlarged-split" (parent := "execution") (uses := "unified-reuse-closure-enlarged-room, unified-reuse-closure-enlarged-live, unified-reuse-closure-enlarged-counts") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.enlargedRoom_split") (autoDeps := false)
The joint condition holds exactly when both separate tests pass.
:::

:::proof "unified-reuse-closure-enlarged-split"
A successful lookup determines one cell at each address. Combine the
liveness witness with the bound at that same cell. For the parent,
survival supplies the premise of its count bound.
:::

:::theorem "unified-reuse-closure-enlarged-first" (parent := "execution") (uses := "unified-reuse-closure-enlarged-live, unified-reuse-closure-enlarged-counts, unified-reuse-closure-retain-counts") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.EnlargedLive.first, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.EnlargedCounts.first") (autoDeps := false)
Suppose the first row refers only to addresses below the allocation
cursor. Liveness of the combined row gives liveness of the first row.
The count bound for the combined row gives the first count bound
independently of liveness.
:::

:::proof "unified-reuse-closure-enlarged-first" (uses := "unified-reuse-closure-child-count, unified-reuse-closure-retain-demand")
Restrict the condition to the first row. The first take can only
increase the counts of older cells or leave them unchanged. The
combined row demands at least as much space as the first row, including
the single check for a repeated persistent address.
:::

:::definition "unified-reuse-closure-reapply-room" (parent := "execution") (uses := "source-runtime-model, unified-reuse-closure-enlarged-live, unified-reuse-closure-enlarged-counts") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ReapplyRoom") (autoDeps := false)
The dispatch proof uses a static count bound for both calls.
A shared first call needs live initial captures. A shared second
call needs the combined row to survive the first take.
:::

:::theorem "unified-reuse-closure-reapply-guards" (parent := "execution") (uses := "unified-reuse-closure-reapply-room, unified-reuse-closure-enlarged-live, unified-reuse-closure-enlarged-room") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.enlargedRoom_iff_reapply_live") (autoDeps := false)
Suppose all initial captures precede the first allocation. The joint
budget holds exactly when the two-call condition holds and the
combined row survives, regardless of the second owner count.
:::

:::proof "unified-reuse-closure-reapply-guards" (uses := "unified-reuse-closure-enlarged-split, unified-reuse-closure-enlarged-first")
Split the joint budget into count bounds and survival. Survival
implies liveness of the initial captures, so it supplies both
conditional guarantees. Conversely, keep the count bounds from
the two-call condition and use the given survival directly.
:::

:::theorem "unified-reuse-closure-enlarged-criterion" (parent := "execution") (uses := "unified-reuse-closure-enlarged-live, unified-reuse-closure-enlarged-counts, unified-reuse-closure-child-count, closure-origin-room") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.enlargedRoom_iff") (autoDeps := false)
Suppose the first captures refer only to older addresses and the
arguments may also refer to the first parent. Given the exact lookups
after the first take and allocation, the initial liveness test is
equivalent to liveness of all combined captures. The count test is
equivalent to the dispatch bound at the new address, even with a
dead capture.
:::

:::proof "unified-reuse-closure-enlarged-criterion" (uses := "unified-reuse-closure-count-zero, unified-reuse-closure-retain-demand")
Split references at the initial cursor. At the cursor, all occurrences
come from the supplied arguments and liveness is exactly survival of the
first parent. Below the cursor, use the lookup after the first take,
including the possibility of absence. No reference can name the new
parent, so its decrement gives no credit.
:::

:::theorem "unified-reuse-closure-strict-step" (parent := "execution") (uses := "concrete-runtime-relation, closure-origin-room") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.compiledUnderapplication_step") (autoDeps := false)
Consider a nonempty call through a closure local with too few arguments
for saturation. Assume an adapted let, a selected declaration, compatible
argument kinds, a heap-capable result slot and a successful source take.
Require the related state, aligned tables, runtime operation bound and
room for the captured references and enlarged closure.

Three source transitions bind the new closure and restore the surrounding
joins and frames. The compiled call preserves the table alignment and
slot count, extends the witness and establishes the continuation at the
new local. Any postcondition proved for that continuation carries back
to the let, with its caller stack suffix. The enlarged row names only
earlier addresses. The caller can take the new closure immediately.
:::

:::proof "unified-reuse-closure-strict-step" (uses := "unified-reuse-closure-pap-exclusive, unified-reuse-closure-selection, unified-reuse-closure-compiled-site, unified-reuse-closure-pap-slot, unified-reuse-closure-generated-dispatch, unified-reuse-closure-call-three")
Read the site and continuation from the adapted let. Reconcile the
compiled argument kinds and the result index with the caller's locals.
Apply generated dispatch and the three source steps to the same take.
The new closure has one owner and transfers both rows directly.
Use the call rule to place the local write before the continuation.
:::

:::theorem "unified-reuse-closure-pap-rc-call" (parent := "execution") (uses := "concrete-runtime-relation, unified-reuse-closure-retain-counts, unified-reuse-closure-enlarged-live, unified-reuse-closure-enlarged-counts, unified-reuse-closure-child-count, closure-origin-room") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.compiledPap_rc_underapply") (autoDeps := false)
Consider an adapted PAP let, a checked sequence of increments and
decrements on its result, and a nonempty call leaving some parameters
unfilled. Assume the count scan succeeds from one, the target is selected,
both argument rows evaluate and refine the corresponding parameter
prefixes, and the first row has a PAP operand witness. Require the
compiled heap result slots, related locals, installed tables, aligned
witness, representable arity and import range, count room on the
initial heap, and a reserve for both allocations. Only a scan ending
above one needs live captures.

The continuation starts after four source transitions plus one per
count instruction. The cursor advances by two. The second closure holds
the combined captures. The first survives exactly when the scan ended
above one. Every older lookup has the predicted result. The source can
take the fresh closure immediately. No capture names this fresh
closure. The caller retains its number of local slots.
The initial tests separately characterize liveness of the
combined row and its dispatch bound. Any Wasm
postcondition proved for the related continuation carries back to the
whole block.
:::

:::proof "unified-reuse-closure-pap-rc-call" (uses := "unified-reuse-closure-pap-rc-prefix, unified-reuse-closure-pap-fresh, unified-reuse-closure-operation-count, unified-reuse-closure-rc-accounting, unified-reuse-closure-take, unified-reuse-closure-strict-step, unified-reuse-closure-rc-cells, unified-reuse-closure-rc-concat, closure-origin-older, unified-reuse-closure-enlarged-criterion")
Use the creation and count prefix. The evaluated operands name only
earlier cells. The owner count determines whether a take requires
live captures. Apply the strict call rule to that take.
The strict call gives a bound for both rows and a successful next take.
Restrict that bound to the supplied row. Use the exact heap effects
to apply the initial test. Use the width preserved by
the generated dispatch to carry the caller layout to the next let.
Concatenate the source paths and compose the Wasm continuation proofs.
:::

:::theorem "unified-reuse-closure-pap-rc-return" (parent := "execution") (uses := "concrete-runtime-relation, unified-reuse-closure-retains-location, physical-value-relation") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.compiledPap_rc_return") (autoDeps := false)
Suppose a supported named export creates a closure, performs a checked
count sequence on it, strictly underapplies it and returns the result.
Start with a nonempty saturated source invocation and related Wasm
parameters of the required length. Assume the successful scan, compiler
and ABI conditions of the block theorem, enough initial space and erased
source values at void capture positions.

The source runner finishes exactly at fuel seven plus the length of the
sequence, or at any larger fuel, with one determined observation. It
returns the closure at location one with the combined arguments.
The Wasm export terminates with the corresponding physical value above
the unchanged caller stack tail.

The source can take the result. The combined row is live exactly when
the arguments omit location zero or its parent survives. Matching the
returned word also succeeds for a released parent. Only a captured
parent that survives needs room for the extra occurrences. The snapshot
represents the combined row and the resulting store realizes the source
take with the same reserve.
:::

:::proof "unified-reuse-closure-pap-rc-return" (uses := "closure-origin-slots, unified-reuse-closure-pap-entry, unified-reuse-closure-pap-operands-void, unified-reuse-closure-pap-rc-call, closure-origin-fuel, closure-origin-export, closure-origin-capacity, unified-reuse-closure-consumption")
The initial witness excludes heap references from the first captures.
Recover both destinations from the generated layout, normalize the
void operands and apply the block theorem. Creation and
the three call transitions cost four steps plus the count edits. The
entry fuel rule adds three. The export rule lifts the physical return
through the block with the caller's suffix intact. For a subsequent hit,
the initial heap is empty, so only the first parent can occur as a
heap argument. Read liveness from its survival. Use only the count
test to establish the capacity premise of the matcher.
Use the mapped address of the returned word in the consuming matcher.
:::

:::theorem "unified-reuse-closure-mixed-witness" (parent := "execution") (uses := "return-post") (tags := "program-instance, retire-after-return") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.reuseThenApply_source, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.reuseThenApply_wasm") (autoDeps := false)
A unique `Option.some` allocation is reset and reused before becoming the
first capture of a partial application. An underapplication adds a capture.
Saturation reads the replacement field and releases the two closures and
the constructor. The production pipeline returns tagged seven and relates
the complete final runtime, with exactly 128 bytes added to the heap cursor.
:::

:::theorem "unified-reuse-closure-tagged-boundary" (parent := "execution") (uses := "return-post") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.taggedPartialApplication_boundary") (autoDeps := false)
A PAP with a `.tagged` return ABI passes production admission, lowering,
validation, adaptation and host resolution. The source returns a heap closure.
The `.tagged` return relation relates only semantic tagged references, so the
export cannot satisfy the unified postcondition at that ABI.
:::

:::theorem "unified-reuse-closure-candidate-boundary" (parent := "execution") (uses := "return-post") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.saturatedClosureCandidate_boundary") (autoDeps := false)
A locally allocated `.tobject` PAP captures one argument of a two-parameter
declaration. The application supplies a `.tobject` to the remaining `.uint64`
slot. The source callee ignores that slot and returns the capture. Production
admission, lowering, validation, adaptation and host resolution all succeed.
With the generated tables installed and agreeing with the initial witness,
the export reaches `unreachable` because dispatch has no matcher for the
callee with one fixed argument.
:::

:::theorem "resident-array-wasm-bytes" (parent := "execution") (uses := "wasm-binary-decoder, named-source-entry, executable_evaluation") (tags := "program-instance, retire-after-linking") (lean := "FirBlueprint.Targets.ResidentArrayWasmBytes.residentArrayProductionBinary, FirBlueprint.Targets.ResidentArrayWasmBytes.residentArrayWasmBytesPreservation") (autoDeps := false)
Production lowering and resident linking compile two Array exports to one
zero-import Wasm binary. Both exports call `Array.emptyWithCapacity` with a
runtime capacity and push two runtime values. One returns `Array.size` and the
other reads a runtime index with `Array.get!Internal`. The decoded binary
terminates under `Wasm.HostEnv.empty` on five invocations that agree with the
source interpreter. They cover in-place pushes and capacity growth, both
in-bounds reads, and the out-of-bounds fallback. The execution proof checks
the final Array header, both payload slots, and the allocator frontier.
:::

# Cycle 7 formalization frontier

These targets record the Cycle 7 proof slices, checked fixtures, and current
compiler or linker boundaries while the remaining end-to-end obligations stay open.

:::theorem "resident-closures-wasm-bytes" (parent := "execution") (tags := "open") (uses := "heap-allocating-resident-linking, unified-reuse-closure-mixed-witness") (autoDeps := false)
Lift higher-order Lean partial application (`.pap`), closure extension via
underapplication, and saturated closure dispatch (`.fvar` through resident
closure allocation and table-based `call_indirect` / `fir_apply`) through
`lowerSupported`, `ResidentLinker.linkModule`, `validateModule`,
`FirTalos.adapt`, `encodeValidated`, and `decodeWasmModule` to a closed
zero-import `.wasm` binary executing under `Wasm.HostEnv.empty`, proving
agreement with the source interpreter across partial application,
underapplication, saturation, and linear-memory closure headers.

The table-based dispatch requirement needs a compiler and binary-format
change. The current lowerer checks the closure header and reads its captures.
{name FirBlueprint.Targets.ResidentClosureDispatchBoundary.underappliedCandidate_extendsCaptures}`underappliedCandidate_extendsCaptures`
shows that underapplication requests a new closure with extended captures.
{name FirBlueprint.Targets.ResidentClosureDispatchBoundary.saturatedCandidate_callsDeclaration}`saturatedCandidate_callsDeclaration`
shows that saturation calls the selected declaration directly.
The closure target IDs in linear memory are metadata for the header checks.
{name FirBlueprint.Targets.ResidentClosureDispatchBoundary.adapt_hasNoDispatchTable}`adapt_hasNoDispatchTable`
proves that successful adaptation has empty Wasm table and element spaces.
{name FirBlueprint.Targets.ResidentClosureDispatchBoundary.encodeValidated_hasNoDispatchTable}`encodeValidated_hasNoDispatchTable`
proves that production encoding emits neither section.
:::

:::theorem "resident-reuse-wasm-bytes" (parent := "execution") (tags := "open") (uses := "heap-allocating-resident-linking, reuse-exact-budgets, unified-reuse-closure-mixed-witness") (autoDeps := false)
Lift in-place constructor reuse (`.reset` / `.reuse`) through
`lowerSupported`, `ResidentLinker.linkModule`, `validateModule`,
`FirTalos.adapt`, `encodeValidated`, and `decodeWasmModule` to a closed
zero-import `.wasm` binary executing under `Wasm.HostEnv.empty`, proving both
the unique (`rc = 1`) in-place reuse path that preserves the allocator frontier
and overwrites fields in linear memory and the shared (`rc > 1`) fallback
allocation path that leaves the shared input cell intact.

The {bpref "resident-reuse-import-boundary"}[checked import boundary] blocks
this lift for the capacity-tracked pair swap. The resident linker needs
implementations of both runtime operations before the closed binary can be
encoded and run.
:::

:::theorem "resident-reuse-import-boundary" (parent := "execution") (lean := "FirBlueprint.Targets.ResidentReuseWasmBytesBoundary.trackedPairAccepted, FirBlueprint.Targets.ResidentReuseWasmBytesBoundary.closedPolicyRejectsRetainedImports") (autoDeps := false)
The capacity-tracked pair swap passes source admission. A valid resident
module with function imports fails the zero-import postcondition.
The executable regression lowers the pair swap and runs the full application
policy with public-export pruning. It checks rejection and identifies exactly
`fir.reset_0` and `fir.reuse_1` when the closure checks are disabled for diagnosis.
:::

:::theorem "resident-bytearray-wasm-bytes" (parent := "execution") (tags := "open") (uses := "resident-array-wasm-bytes, resident-heap-object-wasm-bytes") (autoDeps := false)
Lift dynamic `ByteArray` operations (`ByteArray.emptyWithCapacity`,
`ByteArray.push`, capacity growth/reallocation, `ByteArray.size`, and indexed
reads `ByteArray.get!` / `ByteArray.uget`) through `ResidentByteArray`,
`lowerSupported`, `ResidentLinker.linkModule`, `validateModule`,
`encodeValidated`, and `decodeWasmModule` to a closed zero-import `.wasm`
binary executing under `Wasm.HostEnv.empty`, proving agreement with the source
interpreter and verifying linear-memory byte payloads and allocator frontiers.
:::

The {bpref "resident-bytearray-wasm-bytes-fixture"}[checked fixture] isolates
the production linker equation. The resident ByteArray pass rewrites the
linker's call probe through the private partial definition
`Fir.Wasm.Emit.ResidentByteArray.rewriteInstruction`. Kernel reduction stops
at that definition, including on the probe's calls to the selected ByteArray
imports. Completing the target requires kernel-visible rewrite equations for
the production pass.

:::theorem "resident-bytearray-wasm-bytes-fixture" (parent := "execution") (tags := "program-instance, retain-control") (lean := "FirBlueprint.Targets.ResidentByteArrayWasmBytes.residentByteArrayLowering, FirBlueprint.Targets.ResidentByteArrayWasmBytes.residentByteArrayReadSelection, FirBlueprint.Targets.ResidentByteArrayWasmBytes.residentByteArrayFixtureBinary, FirBlueprint.Targets.ResidentByteArrayWasmBytes.residentByteArrayWasmBytesPreservation") (autoDeps := false)
Production lowering accepts two impure LCNF exports with runtime capacity and
byte arguments. Evaluation of the resident linker supplies a concrete image.
Lean checks that the image validates, encodes to version-1 Wasm bytes, and
decodes with zero imports. Under `Wasm.HostEnv.empty`, four invocations
agree with the source interpreter using a fixture-local implementation of
the ByteArray externals. The invocations check size and both in-bounds
`ByteArray.uget` indices, including
agreement with `ByteArray.get!` at those indices. The resident selector
supports `uget` and leaves direct `get!` imports unresolved. The execution
proof checks the live header, packed payload and allocator frontier for
in-place pushes and growth, including release of the original cell after
the second push copies its first byte.
:::

:::theorem "resident-array-universal-wasm-bytes" (parent := "execution") (tags := "refuted") (uses := "resident-array-wasm-bytes") (autoDeps := false)
The original question asked for preservation under `Wasm.HostEnv.empty` for
every immediate capacity, payload and index. The unrestricted statement is
false, even for the size export with two small payloads.

The {bpref "resident-array-bounded-universal-wasm-bytes"}[bounded theorem]
covers capacities whose final allocator frontier fits in wasm32.
:::

:::proof "resident-array-universal-wasm-bytes" (uses := "resident-array-wasm-bytes-capacity-boundary")
Take the capacity whose header and slots occupy the whole wasm32 address
space. The source returns two and the decoded export traps.
:::

:::theorem "resident-array-wasm-bytes-capacity-boundary" (parent := "execution") (uses := "resident-array-wasm-bytes") (tags := "program-instance, retain-control") (lean := "FirBlueprint.Targets.ResidentArrayWasmBytes.residentArrayCapacityBoundary") (autoDeps := false)
At capacity `536870908`, the source size export pushes `7` and `9` and returns
`2`. This capacity fits an immediate Nat. The 32-byte header and the 8-byte
slots require exactly $`2^{32}` bytes, which overflows the resident helper's
32-bit allocation size. The decoded production export traps before allocating
and cannot terminate successfully under `Wasm.HostEnv.empty`.
:::

:::theorem "resident-array-bounded-universal-wasm-bytes" (parent := "execution") (uses := "resident-array-wasm-bytes") (tags := "program-instance, retire-after-linking") (lean := "FirBlueprint.Targets.ResidentArrayWasmBytes.residentArrayBoundedUniversalWasmBytes") (autoDeps := false)
Both exports of the decoded zero-import production Array binary preserve the
source interpreter's result for arbitrary immediate payloads, fallback values,
and indices. The capacity budget requires the final allocator frontier to fit
in a wasm32 word, including the original allocation and the replacement at
capacity zero or one. The proof covers in-place pushes at capacity two and
above, reallocation at the smaller capacities, and linear-memory growth when
the allocation crosses the initial page. The size export returns two. The
read export returns the first or second payload at index zero or one and the
fallback at every greater immediate index. Both exports terminate under
`Wasm.HostEnv.empty` with the live Array header, the two payload slots, and
the predicted allocator frontier.
:::

:::theorem "resident-float-wasm-bytes" (parent := "execution") (tags := "open") (uses := "resident-heap-object-wasm-bytes, active-data-segment-adaptation") (autoDeps := false)
Lift IEEE-754 `Float` boxing, unboxing, and arithmetic operations (`Float.add`,
`Float.mul`, and scalar boxing/unboxing via `ResidentFloat` and
`ResidentScalarBox`) through `lowerSupported`, `ResidentLinker.linkModule`,
`validateModule`, `FirTalos.adapt`, `encodeValidated`, and `decodeWasmModule`
to a closed zero-import `.wasm` binary executing under `Wasm.HostEnv.empty`,
proving agreement with IEEE-754 bit patterns and linear-memory heap layout.

The {bpref "resident-float-wasm-bytes-fixture"}[checked fixture] starts from the
image produced by the executable linker. Its remaining proof obligation is the
equation identifying that image as the result of `ResidentLinker.linkModule`.
The Float installer's `rewriteRuntimeInstruction` and
`rewriteExternalInstruction` are partial traversals whose bodies are opaque
to Lean's kernel.
:::

:::theorem "resident-float-wasm-bytes-fixture" (parent := "execution") (uses := "wasm-binary-decoder, symbolic-module-validation") (tags := "program-instance, retain-control") (lean := "FirBlueprint.Targets.ResidentFloatWasmBytes.residentFloatBinaryStages, FirBlueprint.Targets.ResidentFloatWasmBytes.residentFloatWasmBytesPreservation") (autoDeps := false)
A four-export impure LCNF program lowers successfully. The quoted linker image
validates, adapts, encodes to Wasm bytes, and decodes with no imports. The source
interpreter, with `Float.add` and `Float.mul` interpreted by Lean's logical
Float operations, agrees with the decoded module under `Wasm.HostEnv.empty`
on seven invocations. These cover finite addition and multiplication,
rounding a tie to even, a subnormal result, negative zero, a NaN payload
passed through boxing and unboxing, and a `UInt64` round trip. Each invocation
leaves one live 40-byte box at address 1024 with the matching header and
payload, and advances the allocator frontier to 1064.
:::
