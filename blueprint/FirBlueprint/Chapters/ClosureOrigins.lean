import FirBlueprint.Targets.SharedBox
import FirBlueprint.Targets.SharedBoxContinuation
import FirBlueprint.Targets.ObjectAppliedPath
import FirBlueprint.Targets.ObjectFieldHost
import FirBlueprint.Targets.ObjectCompiledRun
import FirBlueprint.Targets.ObjectPhysicalErasure
import FirBlueprint.Targets.ObjectBoundaryReached
import FirBlueprint.Targets.PairScheduleReturns
import FirBlueprint.Targets.PairNumericCheck
import FirBlueprint.Targets.PairCountPath
import FirBlueprint.Targets.PairCapturePath
import FirBlueprint.Targets.PairGeneratedRoot
import FirBlueprint.Targets.PairRuntimeMembers
import FirBlueprint.Targets.PairValidatedFocus
import FirBlueprint.Targets.PairPapBoundary
import FirBlueprint.Targets.PairFrameSafety
import FirBlueprint.Targets.PairInitialWorld
import FirBlueprint.Targets.PairOwnership
import FirBlueprint.Targets.PairOrigin
import FirBlueprint.Targets.PairAcceptance
import FirBlueprint.Targets.PairScheduleExport
import FirBlueprint.Targets.ExportResult
import FirBlueprint.Targets.TerminalReturn
import FirBlueprint.Targets.ProjectedValue
import FirBlueprint.Targets.CheckedProjectionPair
import FirBlueprint.Targets.CheckedUnderapplicationReturn
import FirBlueprint.Targets.CheckedReapplyReturn
import FirBlueprint.Targets.ShortCallControl
import FirBlueprint.Targets.ApplyPrefixABI
import FirBlueprint.Targets.ApplyProjectionABI
import FirBlueprint.Targets.ApplyArgumentEnv
import FirBlueprint.Targets.ApplyArgRefinement
import FirBlueprint.Targets.CompiledPapRcProjectionReturn
import FirBlueprint.Targets.CompiledPapRcReapplyReturn
import FirBlueprint.Targets.ReturnProjectionCallee
import FirBlueprint.Targets.ReturnIdentityABI
import FirBlueprint.Targets.ReturnPositive
import Verso
import VersoManual
import VersoBlueprint
import FirBlueprint.Notation
import FirBlueprint.Targets.DispatchSaturated
import FirBlueprint.Targets.DispatchTakeTotal
import FirBlueprint.Targets.DispatchPhysicalRows
import FirBlueprint.Targets.CallEnterForeign
import FirBlueprint.Targets.CallShortInversion
import FirBlueprint.Targets.CallEffectiveResult

open Verso.Genre Verso.Genre.Manual Informal

#doc (Manual) "Where live closures come from" =>
%%%
tag := "closure-origins"
%%%

A dispatch table can omit a function only if doing so leaves every relevant
call covered. Consider a closure read just before a call. How do we know
that its target is in the table? Follow its payload back through the source
execution. There are three possible sources. Code can partially apply a function, the entry itself
can receive too few arguments, and the host can respond to a request.

# From syntax to a heap invariant
%%%
tag := "closure-origin-invariant"
%%%

:::definition "closure-origin-payload" (parent := "execution") (uses := "source-runtime-model") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ClosureRule, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ClosureHeap, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ClosureOrigin") (autoDeps := false)
At each location, consider only the cell returned by lookup. A heap satisfies
a payload rule if every live closure in such a cell satisfies it. The origin
rule asks that the stored name resolve in the program, that its stored arity
agree with the declaration, that the captured argument count be strictly
smaller, and that the name occur in the selected names.
:::

:::definition "closure-origin-control" (parent := "execution") (uses := "machine_configuration_tuple") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.LetOrigin, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.CodeOrigin, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.AltOrigin, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ProgramOrigin") (autoDeps := false)
Each explicit partial application must name a selected function. A named
call has the same obligation when it supplies too few arguments. Check the
body of every declaration reached by lookup, descending into continuations,
join bodies and every case alternative.
:::

:::definition "closure-origin-sites" (parent := "execution") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapSite, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.originNames, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapCoverage") (autoDeps := false)
A partial application site is a syntactic occurrence of a PAP in a declaration
body, including in a join or case arm. A filter must include the name at every
such site. Without a filter we take the declaration names and require no scan.
:::

:::theorem "closure-origin-coverage" (parent := "execution") (uses := "closure-origin-control, closure-origin-sites") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.programOrigin_of_supportedDecls, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.programOrigin_of_coverage") (autoDeps := false)
If each declaration passes its support check, coverage of the partial
application sites suffices for program origin. The stronger whole-program
support condition supplies these checks as a special case.
:::

:::proof "closure-origin-coverage"
Descend through the supported code. The support check supplies full arity
at each direct call. At each PAP, use the filter hypothesis if present.
Otherwise successful declaration lookup puts its name in the program.
:::

:::definition "closure-origin-state" (parent := "execution") (uses := "closure-origin-payload, closure-origin-control, machine_configuration_tuple, machine_core_result") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.JoinOrigins, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.FrameOrigin, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ControlOrigin, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.StateOrigin, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ResultOrigin") (autoDeps := false)
A state carries its program, the heap origin property and coverage for
its control, saved joins and frames. A core result must preserve the state
condition on a successor or on a state waiting for a host response.
:::

:::theorem "closure-origin-core" (parent := "execution") (uses := "closure-origin-state, core_step_function") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.coreStep_origin") (autoDeps := false)
Given program origin, each core inspection of a state satisfying the
invariant produces a result satisfying the result condition.
:::

:::proof "closure-origin-core"
Split on the control. A fresh partial application records the declaration
arity. Extending an existing closure below arity keeps its name and leaves
a strict prefix. Lookup and heap update lemmas preserve the rule through
reference counting, reset and reuse. Joins and returns restore covered code.
:::

:::definition "closure-origin-host" (parent := "execution") (uses := "external_request_protocol") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NoClosureInjection") (autoDeps := false)
Every live closure payload in the response heap must have occurred in
a live cell before the request. The location may change. The condition places
no restriction on the creation of other kinds of objects.
:::

:::theorem "closure-origin-path" (parent := "execution") (uses := "closure-origin-state, closure-origin-host, finite_machine_steps") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.origin_along_steps") (autoDeps := false)
Every finite machine path preserves the state invariant when the program
has origin coverage and the external specification forbids closure injection.
:::

:::proof "closure-origin-path" (uses := "closure-origin-core, external_resumption")
Iterate the core result. At an external step, transfer the rule from the
old live payload to the returned one before resuming the saved control.
:::

:::theorem "closure-origin-reachable" (parent := "execution") (uses := "closure-origin-state, closure-origin-host, named-source-entry, finite_machine_steps") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.reachable_closure_candidate") (autoDeps := false)
Start with no live closures and enough arguments for the entry declaration.
Assume program origin and a host that forbids closure injection. Use either
all declarations or the declarations filtered by the covered names. At the end
of any executable prefix, each live closure resolves to a member of that table
with the recorded arity and a strict prefix of captured arguments.
:::

:::proof "closure-origin-reachable" (uses := "closure-origin-core, external_resumption")
Establish the initial state condition and iterate it along the executable
steps. Use the resulting heap rule at the given location. The lookup witness
is a program member and its name passes the filter when one is present.
:::

:::theorem "closure-origin-validated" (parent := "execution") (uses := "closure-origin-sites, closure-origin-host, named-source-entry, finite_machine_steps") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.validated_closure_candidate") (autoDeps := false)
For an accepted program starting with an empty heap, the same candidate
conclusion holds with just site coverage for the chosen filter, sufficient
entry arguments and a host that forbids injection.
:::

:::proof "closure-origin-validated" (uses := "closure-origin-coverage, closure-origin-reachable")
Derive program origin from acceptance and site coverage, then use the
executable prefix theorem with the empty initial heap.
:::

# The validation host
%%%
tag := "closure-origin-validation-host"
%%%

:::definition "closure-origin-preservation" (parent := "execution") (uses := "closure-origin-payload, external_request_protocol") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PreservesClosures") (autoDeps := false)
A handler preserves closure properties if, for every rule on payloads, the
rule transfers from the request heap to the heap of every successful response.
:::

:::theorem "closure-origin-allowlist" (parent := "execution") (uses := "closure-origin-preservation") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.validation_preserves") (autoDeps := false)
The FIR validation host preserves every closure property across all its
direct handlers and its fixed-width dispatch table.
:::

:::proof "closure-origin-allowlist"
For arithmetic, check the heap effects of decoding and allocation. For a
shared array, account for the references retained during the copy. For an
in-place update, the new cell holds an array. Neither operation creates a
closure payload. Apply the corresponding facts at each branch of the actual
dispatch function and at every entry in its named table.
:::

:::theorem "closure-origin-no-injection" (parent := "execution") (uses := "closure-origin-host") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.validation_noInjection") (autoDeps := false)
Every live closure returned by the validation host was already live
somewhere in the request heap.
:::

:::proof "closure-origin-no-injection" (uses := "closure-origin-allowlist")
Choose the rule that a payload occurs in a live cell of the original
heap. The input satisfies it by construction, so the response does too.
:::

:::theorem "closure-origin-validation-run" (parent := "execution") (uses := "closure-origin-sites, named-source-entry, finite_machine_steps") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.validation_closure_candidate") (autoDeps := false)
For any executable prefix using the FIR validation host, every live closure
selects a declaration with the right arity and a strict capture prefix.
The program must be supported, the entry sufficiently applied, the initial
heap empty and the chosen table either complete or filtered by names
covering the partial application sites.
:::

:::proof "closure-origin-validation-run" (uses := "closure-origin-validated, closure-origin-no-injection")
Instantiate the candidate theorem with the validation host and its
proved response property.
:::

This supplies the membership part of the {bpref "closure-call-closure"}[closed
ingress question] for the executions just described. It leaves two separate
issues. A particular pruning algorithm must justify its site coverage, and
a saturated call must meet the dispatcher's calling convention. Membership
alone says nothing about the types of its arguments.

# Reconstructing a saturated call
%%%
tag := "closure-entry-reconstruction"
%%%

Watch a let binding stage a closure invocation. If the machine next
enters code, compare its stack with the one just after staging. An extra
application frame means the caller supplied too many arguments. An
unchanged stack identifies exact saturation. This lets us recover the
split between captured and supplied arguments from two source steps.

:::theorem "closure-origin-stage" (parent := "execution") (uses := "core_step_function") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.closure_stage_invert") (autoDeps := false)
If a variable application in a let binding steps to a pending value
invocation, the environment supplies the function and evaluation supplies
a nonempty argument array. The sole change besides control is the saved
binding frame, including the caller's joins.
:::

:::proof "closure-origin-stage"
Invert the evaluation of the binding. Empty arguments would have
returned the variable immediately. Successful evaluation preserves length.
:::

:::theorem "closure-origin-take" (parent := "execution") (uses := "source-runtime-model") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.takeClosure_invert, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.takeClosure_cases") (autoDeps := false)
A successful take identifies a live cell at the supplied location with
exactly the returned payload. The cell was persistent or had positive
reference count. The result records which operation ran, including the
intermediate heap before a shared parent retained its captures.
:::

:::proof "closure-origin-take"
Inspect the live lookup, the object tag and each ownership branch.
A zero count on an ordinary cell raises a fault.
:::

:::theorem "closure-origin-invocation" (parent := "execution") (uses := "core_step_function") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.closure_invoke_invert, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.invokeDecl_code_invert") (autoDeps := false)
If a pending invocation steps to code, a successful take supplied a
function and captures. The corresponding declaration has that code body.
It received at least its arity and bound the corresponding prefix.
The named invocation preserves the runtime produced by the take.
:::

:::proof "closure-origin-invocation"
Invert the closure invocation and then the named invocation. A fault,
a freshly allocated partial application and a foreign request each have
a different result from entry into code.
:::

:::theorem "closure-origin-short" (parent := "execution") (uses := "core_step_function") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.invokeDecl_yielded_iff") (autoDeps := false)
For a known declaration, direct invocation yields a value immediately
exactly when the argument count is below arity.
:::

:::proof "closure-origin-short"
In the short branch the machine allocates a closure. The other branch
can enter code, request a host call or fault. A global cache hit takes
place outside this invocation function.
:::

:::theorem "closure-origin-excess" (parent := "execution") (uses := "core_step_function") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.invokeDecl_excess") (autoDeps := false)
An internal call with extra arguments binds the prefix, clears joins
and pushes an application frame containing the nonempty suffix.
:::

:::proof "closure-origin-excess" (uses := "named-entry-arity")
Split the argument array at the parameter count and use length to
establish successful binding and to exclude the nullary cache case.
:::

:::theorem "closure-origin-saturation" (parent := "execution") (uses := "core_step_function") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.invokeDecl_saturated_invert") (autoDeps := false)
When an invocation enters code and preserves the frame stack, the
number of arguments is exactly the arity. The new environment binds
the entire array and entering the declaration preserves the runtime.
:::

:::proof "closure-origin-saturation" (uses := "closure-origin-invocation, closure-origin-excess")
The code entry gives the lower bound. Any excess would increase the
stack length by one. At equality the prefix is the whole array.
:::

:::theorem "closure-origin-entry" (parent := "execution") (uses := "core_step_function") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.invokeDecl_exact_of_bindParams") (autoDeps := false)
For a nonempty call to internal code whose full argument array binds
successfully, the machine installs that environment, clears the joins
and preserves the frames and runtime.
:::

:::proof "closure-origin-entry" (uses := "named-entry-arity")
Successful binding fixes the array length. The remaining suffix is
empty, and the argument array excludes the nullary cache branch.
:::

:::theorem "closure-origin-foreign" (parent := "execution") (uses := "external_request_protocol, external_resumption") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.executeStep_invokeValue_exact_external") (autoDeps := false)
After a successful take, an exactly saturated nonempty foreign call
with a successful host response resumes with the corresponding external
event recorded.
:::

:::proof "closure-origin-foreign"
Reduce the external declaration entry to its request and waiting
state, then substitute the successful host call in the executable step.
:::

:::theorem "declaration-parameter-kinds" (parent := "execution") (uses := "declaration-support-check") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.supported_parameterKinds_of_decl") (autoDeps := false)
A supported declaration has one ABI kind per parameter.
:::
:::proof "declaration-parameter-kinds" (uses := "abi-kinds-and-carriers")
The support check folds the parameters into the local environment.
Each iteration supplies the classification needed by the parameter map.
:::

:::theorem "closure-origin-parameters" (parent := "execution") (uses := "wasm-support-check") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.supported_parameterKinds") (autoDeps := false)
Every declaration found in a supported program has a parameter
kind array of the same length as its parameter array.
:::

:::proof "closure-origin-parameters" (uses := "declaration-parameter-kinds")
Project declaration support at the selected name and apply the
local classification result.
:::

:::theorem "closure-origin-site" (parent := "execution") (uses := "source-runtime-model") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.closure_compiled_witness") (autoDeps := false)
Given successful compilation, lookup and evaluation of a nonempty
variable call, a matching result local and an optional name filter, a
call site witnesses the exact dispatch instructions and semantic arguments.
:::

:::proof "closure-origin-site" (uses := "unified-reuse-closure-compiled-site, unified-reuse-closure-selection")
Invert compilation for the result kind. Filtering establishes that
all table entries belong to the program. Assemble the site with those
facts and the supplied equations.
:::

:::definition "closure-origin-refinement" (parent := "execution") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.CallRefinement") (autoDeps := false)
The compiled argument kinds must refine the parameter suffix after
the captures. The effective result kind must exist and refine the kind
expected by the caller. The two comparisons follow the direction in
which the values travel.
:::

:::theorem "closure-origin-resolution" (parent := "execution") (uses := "closure-origin-refinement, source-runtime-model") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.resolution_iff_refinement") (autoDeps := false)
For an internal call with known live payload, selected target,
parameters, exact saturation and binding, a resolution exists exactly
when the directional comparisons hold.
:::

:::proof "closure-origin-resolution"
A resolution determines the same location, cell, declaration and kinds
by uniqueness of lookup. Conversely insert the comparisons in the
resolution with the given data.
:::

:::definition "closure-origin-witness" (parent := "execution") (uses := "closure-origin-refinement") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ReconstructedCall") (autoDeps := false)
A reconstructed call ties one compiler site to one source transfer.
It records the dispatch instructions, the heap take ending at the callee
runtime, the selected declaration and body, the arity split and the
callee environment. It characterizes when a resolution exists.
:::

:::theorem "closure-origin-reconstruction" (parent := "execution") (uses := "closure-origin-state, closure-origin-witness, core_step_function") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.reconstruct_call") (autoDeps := false)
Suppose a supported program has the origin invariant and the table is
selected by the corresponding optional filter. A compiled variable call
with a matching result local first stages a value invocation, then enters
code without another frame. These two source steps reconstruct the call.
:::

:::proof "closure-origin-reconstruction" (uses := "closure-origin-stage, closure-origin-take, closure-origin-invocation, closure-origin-saturation, closure-origin-parameters, closure-origin-site, closure-origin-resolution")
Invert staging to obtain the site inputs. Follow the take back to its
live payload and use origin to identify the selected declaration. The
frame comparison fixes the arity split. The same inversion identifies
the callee runtime with the result of the take.
The parameter check and binding leave precisely the two ABI comparisons.
:::

:::theorem "closure-origin-prefix" (parent := "execution") (uses := "closure-origin-sites, closure-origin-state, named-source-entry, finite_machine_steps") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.validation_prefix_origin") (autoDeps := false)
Every validation prefix from an empty heap and sufficiently applied
entry in a supported program satisfies the invariant under site coverage.
:::

:::proof "closure-origin-prefix" (uses := "closure-origin-coverage, closure-origin-core, closure-origin-no-injection, external_resumption")
Initialize the invariant and propagate it through internal steps and
the validation host's responses.
:::

:::theorem "closure-origin-run" (parent := "execution") (uses := "closure-origin-sites, closure-origin-witness, core_step_function, finite_machine_steps") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.reconstruct_validation_call") (autoDeps := false)
On the validation run, the same two-step reconstruction follows from
program support, site coverage, the chosen filter, sufficient entry
arguments, successful compilation and the result local.
:::

:::proof "closure-origin-run" (uses := "closure-origin-prefix, closure-origin-reconstruction")
Apply the prefix invariant at the let binding and reconstruct from
the two subsequent inspections.
:::

# Reading a dispatcher
%%%
tag := "closure-dispatcher-diagnosis"
%%%

The {bpref "unified-reuse-closure-candidate-boundary"}[missing matcher example]
distinguishes declaration membership from the existence of a matching
branch. Even when the branch exists, a proof about directional refinement
has to account for the difference between the compiler's compatibility
test and the types expected by a consumer.

:::definition "closure-origin-matcher" (parent := "execution") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.HasCallMatcher") (autoDeps := false)
The generated list for this declaration contains a test of the
closure variable against the target name, arity and capture count.
:::

:::theorem "closure-origin-admission" (parent := "execution") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.saturated_matcher_iff") (autoDeps := false)
At exact saturation with a strict capture prefix, compilation at
that count succeeds exactly when the argument suffix is Lean-compatible
and an effective, Lean-compatible result kind exists.
:::

:::proof "closure-origin-admission"
Reduce the compiler's bounds and saturation tests. The remaining
guards check the argument and result kinds. On success the body reads
the captures, runs the argument code, calls the target and stores the result.
:::

:::theorem "closure-origin-table" (parent := "execution") (uses := "closure-origin-matcher") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.saturated_matcher_mem_iff") (autoDeps := false)
With known parameter kinds, exact saturation and a strict prefix,
the required matcher occurs in the declaration's list exactly when the
compiler succeeds at the specified capture count.
:::

:::proof "closure-origin-table" (uses := "closure-origin-admission")
The count belongs to the range searched by the compiler. Every
successful branch records its own count, so no other count can provide
that matcher.
:::

:::definition "closure-origin-gap" (parent := "execution") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectGap, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ArgumentGap, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.CallGap") (autoDeps := false)
An object gap occurs when two object-like kinds differ and the
receiver requires a precise kind. For a row, a common index witnesses
the gap. For a saturated call, check the uncaptured argument suffix
and the result. For a partial application, check the fixed prefix.
:::

:::theorem "closure-origin-diagnosis" (parent := "execution") (uses := "closure-origin-gap") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.abiKind_leanCompatible_and_not_refines_iff, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.kindsRefine_eq_false_iff_of_kindsLeanCompatible, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.kindsRefine_iff_no_argument_gap") (autoDeps := false)
Among Lean-compatible kinds, failure of directional refinement is
exactly an object gap. Compatible rows refine in the required direction
if and only if no such index exists.
:::

:::proof "closure-origin-diagnosis"
Check the scalar cases and locate a failed comparison in the zipped
arrays. Compatibility gives both length equality and the comparison at
the same index.
:::

:::theorem "closure-origin-criterion" (parent := "execution") (uses := "closure-origin-refinement, closure-origin-matcher, closure-origin-gap") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.callRefinement_iff_matcher_without_gap") (autoDeps := false)
For a known parameter array and an exactly saturated strict prefix,
directional refinement holds exactly when the matcher occurs and there
is no gap.
:::

:::proof "closure-origin-criterion" (uses := "closure-origin-table, closure-origin-admission, closure-origin-diagnosis")
Refinement implies compatibility. In the reverse direction, a failed
refinement would identify a gap in either the argument suffix or the
result, contradicting the hypothesis.
:::

:::theorem "closure-origin-coarse" (parent := "execution") (uses := "closure-origin-gap") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.no_argument_gap_of_tobject") (autoDeps := false)
If every object-like receiver has the general object kind, no
argument row can have an object gap with that receiver row.
:::

:::proof "closure-origin-coarse"
A witness would select a precise object receiver in the row.
:::

:::theorem "closure-origin-broad" (parent := "execution") (uses := "closure-origin-refinement") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.kindsRefine_of_leanCompatible_tobject, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.saturated_candidate_iff_refinement") (autoDeps := false)
If each object-like receiving slot expects the general object kind,
success at the saturated capture count alone is equivalent to directional
refinement.
:::

:::proof "closure-origin-broad" (uses := "closure-origin-admission, closure-origin-coarse, closure-origin-diagnosis")
The general receivers rule out a gap in the argument row. The same
reasoning applies to the result. Compatibility therefore implies
refinement on both sides of the call.
:::

:::theorem "closure-origin-unique" (parent := "execution") (uses := "source-runtime-model") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.closure_site_unique, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.closure_resolution_unique") (autoDeps := false)
The site is unique for a fixed compiler context, binding and source
environment. The resolution is unique for a fixed site and runtime.
:::

:::proof "closure-origin-unique"
Equality of the binding fixes the closure variable and its arguments.
Deterministic lookups, evaluation, compilation and parameter binding fix
each remaining data field.
:::

:::theorem "closure-origin-decision" (parent := "execution") (uses := "closure-origin-witness, closure-origin-matcher, closure-origin-gap") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.reconstructed_matcher_criterion") (autoDeps := false)
For a reconstructed call, there is a unique compiler site. Its
selected declaration has the entered body and an exact split of the
parameter array. A unique resolution exists exactly when that declaration
emits the matcher and no object gap occurs.
:::

:::proof "closure-origin-decision" (uses := "closure-origin-criterion, closure-origin-unique")
Use the split to apply the matcher criterion, then the resolution
equivalence stored in the reconstruction. Uniqueness excludes a second
choice of site or resolution.
:::

These statements concern one source transfer and the generated matcher
list for its target. Executing the selected body also requires the runtime
relation, the captured-field conversions and the callee simulation. The
{bpref "closure-call-closure"}[general admission question] remains open.

# Running the selected branch
%%%
tag := "closure-dispatch-consumption"
%%%

A successful matcher can change the store. A unique closure becomes
dead, while a shared closure releases a reference and retains its
captures. The branch must read the capture snapshot and enter the
callee in the store left by that operation.

:::theorem "closure-origin-transfer" (parent := "execution") (uses := "closure-origin-witness") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.reconstructed_consumption") (autoDeps := false)
Given a reconstruction and a resolution at its site, the take in
the resolution produces the observed runtime. Its callee environment,
code and compiled dispatch instructions agree with the reconstruction.
:::

:::proof "closure-origin-transfer" (uses := "closure-origin-unique, closure-origin-take")
Identify the two sites. Inverting the take fixes the location and
payload. Declaration lookup and parameter binding then fix the callee.
:::

:::theorem "closure-origin-allmatchers" (parent := "execution") (uses := "closure-origin-refinement, closure-origin-gap") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.callRefinement_iff_dispatch_matcher_without_gap") (autoDeps := false)
When program names are unique, the criterion for a selected target
can search the entire dispatch table for its matcher.
:::

:::proof "closure-origin-allmatchers" (uses := "closure-origin-criterion")
Any declaration emitting that matcher has the same name. Both are
program declarations, so uniqueness identifies them.
:::

:::theorem "closure-origin-bracket" (parent := "execution") (uses := "core_step_function, finite_machine_steps") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.saturated_source_bracket") (autoDeps := false)
A resolved saturated call with a successful take adds exactly three
steps to a callee execution that respects the saved frame. The statement
allows arbitrary caller joins and pending frames.
:::

:::proof "closure-origin-bracket" (uses := "closure-origin-entry")
Two steps stage the call and enter the body. After the body yields,
one more step restores the caller's environment and joins, binding the result.
:::

:::theorem "closure-origin-resume" (parent := "execution") (uses := "finite_machine_steps") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.saturated_source_result") (autoDeps := false)
A successful code result for the callee, in a coherent compiler
context, gives the source call result for any continuation after the take.
:::

:::proof "closure-origin-resume" (uses := "closure-origin-bracket")
Transport the result to the common source program. Protect the
caller's frame while running the body, then use the three additional steps.
:::

:::theorem "closure-origin-ready" (parent := "execution") (uses := "source-runtime-model") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.saturated_take_safe") (autoDeps := false)
A positive count or persistence suffices to take a resolved closure
provided a shared ordinary closure has live heap captures. The allocation
cursor, globals, trace and world are preserved.
:::

:::proof "closure-origin-ready" (uses := "unified-reuse-closure-take, unified-reuse-closure-shared-count")
Apply the take criterion to the live receiver in the resolution.
The exact effect preserves all four fields outside the heap.
:::

:::definition "closure-origin-room" (parent := "execution") (uses := "source-runtime-model, unified-reuse-closure-retain-demand") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.CaptureRoom") (autoDeps := false)
Check the live cells referenced in the capture row. Account for the
parent decrement before computing the available room. A repeated
ordinary reference costs one increment per occurrence. For a persistent
reference the proof reserves one increment in total. The runtime skips
the update on a persistent cell.
:::

:::theorem "closure-origin-uniform-room" (parent := "execution") (uses := "closure-origin-room") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.CaptureRoom.of_bound") (autoDeps := false)
A bound on the count plus the full multiplicity for every live cell
gives room for the captures.
:::

:::proof "closure-origin-uniform-room" (uses := "unified-reuse-closure-demand-bound")
Restrict the bound to referenced cells. The parent decrement cannot
increase a count and the full multiplicity covers either demand.
:::

:::theorem "closure-origin-capacity" (parent := "execution") (uses := "source-runtime-model, closure-origin-room") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.saturated_capture_capacity") (autoDeps := false)
Given the parent lookup and {bpref "closure-origin-room"}[room for
its captures], updating the parent to its decremented count establishes
the matcher's prefix condition. The implication does not require a live
parent. Taking the closure itself still does.
:::

:::proof "closure-origin-capacity" (uses := "unified-reuse-closure-retention-counts")
After the update the parent keeps its liveness and persistence flags.
Other addresses keep their original lookups. Apply the initial count
criterion to the updated heap.
:::

:::theorem "closure-origin-address" (parent := "execution") (uses := "concrete-runtime-relation") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.saturated_address") (autoDeps := false)
In a related caller state for a supported function, the site and
resolution determine valid binding indices and a concrete address for
the closure. The result binding has the expected kind.
:::

:::proof "closure-origin-address"
Use the local layout for both variables. Resolve the semantic
closure in the local frame and read its address from the witness.
:::

:::theorem "closure-origin-instructions" (parent := "execution") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.closure_site_compiledCode") (autoDeps := false)
For an existing site, successful compilation of its let binding
returns exactly the dispatch instructions for that site.
:::

:::proof "closure-origin-instructions" (uses := "unified-reuse-closure-compiled-site")
Invert compilation and compare the resulting local and argument
equations with the equations in the site.
:::

:::theorem "closure-origin-enumeration" (parent := "execution") (uses := "concrete-runtime-relation") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.saturated_enumeration") (autoDeps := false)
For a supported caller, compiling and adapting the binding recovers
the generated list of candidate cases at a mapped live closure. Assume
agreement of the runtime and tables, a successful take and sufficient
capacity for shared captures.
:::

:::proof "closure-origin-enumeration" (uses := "closure-origin-instructions")
The site fixes the dispatch code. Invert adaptation to obtain the
rows, then evaluate their matchers against the same initial store.
:::

:::theorem "closure-origin-first" (parent := "execution") (uses := "concrete-runtime-relation") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.saturated_first_match") (autoDeps := false)
In an enumeration agreeing with the compiler and a related runtime
and tables, a resolution at a mapped address determines a first hit.
Earlier matchers return zero. The hit returns one and agrees on name,
arity and capture count.
:::

:::proof "closure-origin-first"
The resolved declaration supplies a candidate with that identity.
Take the first matching entry and read its identity back from the
matcher result.
:::

:::theorem "closure-origin-consumed" (parent := "execution") (uses := "concrete-runtime-relation") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.saturated_hit_state") (autoDeps := false)
With a successful semantic take, mapped location and sufficient
retention capacity, the selected hit records a related capture snapshot.
The resulting store preserves header capacity and represents the consumed
source runtime at the same allocation reserve.
:::

:::proof "closure-origin-consumed" (uses := "unified-reuse-closure-consumption")
Identify the candidate's operation by its three matcher fields.
Determinism equates its successor with the store given by the consumption
theorem.
:::

:::theorem "closure-origin-rows" (parent := "execution") (uses := "concrete-runtime-relation") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.saturatedClosureCall_physicalArgs_split") (autoDeps := false)
A related physical argument list splits at the capture count into
separately related captured and supplied values. The kinds split at
the same position.
:::

:::proof "closure-origin-rows"
Split the argument relation at the semantic prefix length and use
the arity equation to identify the two parameter slices.
:::

:::theorem "closure-origin-related-inputs" (parent := "execution") (uses := "physical-value-relation, semantic-value-at-abi") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.semanticValuesAtAbi_of_constructorArgumentsRelated") (autoDeps := false)
Every related row of physical and source arguments gives a source
value of the corresponding kind in each position. In particular,
an erased lane represents the erased source value.
:::

:::proof "closure-origin-related-inputs"
Induct along the relation. Each lane carries the required semantic
typing, including those that occupy a machine word but carry no data.
:::

:::theorem "closure-origin-bindings" (parent := "execution") (uses := "concrete-runtime-relation") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.saturated_arguments_env") (autoDeps := false)
The related arguments type the bound callee environment at the
declaration's parameter kinds. The physical argument count is its arity.
:::

:::proof "closure-origin-bindings" (uses := "closure-origin-related-inputs")
Project the semantic typing facts from each related lane and apply
the successful parameter binding. Count the physical lanes.
:::

:::theorem "closure-origin-write" (parent := "execution") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.dispatchResultLocal_set?_total") (autoDeps := false)
If the binding list fits in the combined parameter and local slots,
writing a resolved result slot succeeds. Reading it returns the written
value and every other slot is unchanged.
:::

:::proof "closure-origin-write"
Resolution bounds the index by the length of the binding list.
The local update laws then give both readback and preservation.
:::

:::definition "closure-origin-callee" (parent := "execution") (uses := "concrete-runtime-relation") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.SaturatedCallee") (autoDeps := false)
The induction premise concerns a particular resolved declaration.
For the translated index, a related store after taking the closure and
a related argument list with the callee environment typed, it supplies
a successful capacity-preserving declaration execution. Its source
and caller contexts agree on program and cached declarations. The caller selects a
postcondition on the resulting runtime, value, store and witness.
:::

:::theorem "closure-origin-dispatcher" (parent := "execution") (uses := "closure-origin-callee, concrete-runtime-relation, closure-origin-room") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.compiled_saturated_dispatch") (autoDeps := false)
Given a supported caller and a resolution, the compiled and adapted
binding simulates the saturated source call and writes only the result
slot. Assume the caller runtime, local layout, reuse facts and
allocation descriptors agree, the take succeeds, the referenced cells
have room after the parent decrement and the callee premise holds. The
callee postcondition holds for the call result.
:::

:::proof "closure-origin-dispatcher" (uses := "closure-origin-address, closure-origin-capacity, closure-origin-enumeration, closure-origin-first, closure-origin-consumed, closure-origin-bindings, closure-origin-write, closure-origin-resume, closure-origin-instructions")
Recover the executable cases and select the first hit. Assemble
the captures and supplied values in the resulting store. Invoke the
callee with that store, then use its exact source result and the caller's
result slot to resume the continuation. Compose the two capacity guarantees.
:::

:::theorem "closure-origin-simulation" (parent := "execution") (uses := "closure-origin-witness, closure-origin-callee, concrete-runtime-relation, closure-origin-room") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.reconstructed_saturated_dispatch") (autoDeps := false)
From a reconstructed call in an adapted, supported caller, the full
table's matcher and the absence of an object gap yield a resolution at
the observed callee entry. With the related caller state, allocation
alignment, local lengths, room for the resolved captures and the callee
premise, the enclosing binding simulates the source call.
:::

:::proof "closure-origin-simulation" (uses := "closure-origin-transfer, closure-origin-allmatchers, closure-origin-dispatcher")
Use the selected table criterion to construct the resolution.
Recover the exact take from the source steps. Apply the dispatch theorem
with this runtime as the input to the callee.
:::


# Returning a parameter
%%%
tag := "closure-projections"
%%%

Consider a closure that captures the first of two arguments. A function
returning its first parameter reads the saved value. A function returning
its second parameter reads the value supplied at the call. The same
argument works for a longer prefix and an arbitrary nonempty suffix.
The matcher can change ownership before the function begins, so the
runtime to preserve is the one at callee entry.

:::theorem "closure-origin-generated" (parent := "execution") (uses := "concrete-runtime-relation") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.saturated_generated_row") (autoDeps := false)
A resolved internal call has a generated declaration row. Assume
unique program names, successful lowering and adaptation. The row
carries the generated local layout and the program's cache table.
:::

:::proof "closure-origin-generated"
A successful effective result classification implies that the
declared result has a direct ABI kind. Use the declaration lookup and
the two pipeline equations to select the row with the program's
computed cache table. The caller need not supply its cache list.
:::

:::theorem "closure-origin-declaration-check" (parent := "execution") (uses := "declaration-support-check") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.supportedDecl_of_lowerSupported, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.supported_parameter_ids, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.supported_validation_focus") (autoDeps := false)
Successful lowering certifies each declaration found in the source
program. A checked declaration has distinct parameter identifiers.
For a code body its check gives the initial parameter table and
validates the body at the declaration's effective result.
:::

:::proof "closure-origin-declaration-check"
Select the declaration from the checks performed by lowering. The
identifier check and the body check are separate conjuncts. The
latter requires parameter classification to succeed and uses the
table it produces. Neither step needs a global closure-flow check.
:::

:::theorem "closure-origin-checked" (parent := "execution") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.supported_return_parameter") (autoDeps := false)
For a checked declaration returning a variable, successful effective
result classification implies that the parameter table contains the
variable at a kind compatible with that result.
:::

:::proof "closure-origin-checked" (uses := "closure-origin-declaration-check")
Recover the body check and substitute the effective result.
Invert the return check in its initial local environment.
:::

:::theorem "closure-origin-local" (parent := "execution") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.generated_parameter_local") (autoDeps := false)
A parameter found by validation compiles to a local read at the
same kind in the generated function.
:::

:::proof "closure-origin-local"
Identify the lowered parameter row, reverse it using uniqueness of
names and extend the lookup over the remaining function locals.
:::

:::theorem "closure-origin-semantic" (parent := "execution") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.validated_semantic_parameters") (autoDeps := false)
Given successful validation and parameter classification, folding the
parameters with their computed kinds gives exactly the validated locals.
:::

:::proof "closure-origin-semantic"
Induct on the parameters while following the two successful traversals.
Both extend the accumulator with the same name and kind.
:::

:::theorem "closure-origin-kind" (parent := "execution") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.parameter_kind_at_index, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.findLocalKind?_semanticParameterLocalKinds_inv, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.parameter_names_pairwise_of_binderNamesUnique") (autoDeps := false)
Under name uniqueness, a parameter and kind at the same index
determine a lookup in the semantic parameter table. Conversely every
successful lookup comes from such an index, even without uniqueness.
:::

:::proof "closure-origin-kind"
Track insertion through the zipped rows. Distinct names prevent a
later entry from hiding a chosen parameter. Inverting lookup recovers
an insertion at a matching name.
:::

:::theorem "closure-origin-lookup" (parent := "execution") (uses := "source-runtime-model") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.projection_lookup") (autoDeps := false)
For a resolved call, every variable
found in the semantic parameter table has a value in the callee environment.
:::

:::proof "closure-origin-lookup" (uses := "closure-origin-kind, named-entry-binding-domain")
Recover a parameter from the kind lookup. The domain of the binding
contains its name even when another parameter shares that name.
:::

:::theorem "closure-origin-identity" (parent := "execution") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.straight_return_result, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.straight_return_identity_result, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.straight_return_proj_fst_result, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.straight_return_proj_snd_result, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.straight_return_two_param_result") (autoDeps := false)
If the selected parameter's declared kind refines the declared
result, straight-line result analysis returns that parameter kind.
This includes the identity function and either projection of two
distinct parameters with direct kinds.
:::

:::proof "closure-origin-identity"
For a general object result the compiler consults the returned
variable in the declared parameter table. For a more specific result
the refinement hypothesis forces equality.
:::

:::definition "closure-origin-safe" (parent := "execution") (uses := "concrete-runtime-relation") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ProjectionSafe") (autoDeps := false)
For the selected parameter, either its kind refines the effective
result, the caller accepts the full object family whenever it expects
an object, or the bound value already satisfies the caller's kind.
:::

:::theorem "closure-origin-typed" (parent := "execution") (uses := "closure-origin-safe, concrete-runtime-relation") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.projection_result_refines, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.projection_value_at_result") (autoDeps := false)
Given projection safety, compatibility with the callee result and
a typed environment, the selected binding satisfies the caller's result
kind.
:::

:::proof "closure-origin-typed" (uses := "closure-origin-diagnosis")
Compose refinements when the inner one holds. Otherwise use the
object gap to show that a general receiver accepts the actual kind,
or use the evidence about the value itself.
:::

:::theorem "closure-origin-one" (parent := "execution") (uses := "finite_machine_steps") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.parameter_return_execSteps_inv, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.parameter_return_execSteps_iff, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.parameter_return_source") (autoDeps := false)
A variable return reaches a yield in exactly one step when lookup
succeeds. It preserves the runtime and environment. The yielded value
is exactly the one found by lookup.
:::

:::proof "closure-origin-one"
Invert the first step. A yield with no further frames admits no
successor step. Conversely the lookup constructs that one step.
:::

:::theorem "closure-origin-body" (parent := "execution") (uses := "concrete-runtime-relation") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.adapted_parameter_return") (autoDeps := false)
For a generated return of a parameter, a compiled local read and
a source lookup in a related entry frame give the declaration body
postcondition with unchanged store and the corresponding physical value.
This holds in every context giving the same lookup for that variable.
:::

:::proof "closure-origin-body"
Invert the adapted return. Resolve the local in the entry state,
then use the return instruction rule with the recovered value.
Its only use of the context is to read that local.
:::

:::definition "closure-origin-selected-kind" (parent := "execution") (uses := "abi-kinds-and-carriers") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.projectedKind?") (autoDeps := false)
Build the parameter table used by validation and look up the variable
returned by the projection. This reads the parameter kind before the
caller stores the result in a possibly less precise slot.
:::

:::definition "closure-origin-selected-value" (parent := "execution") (uses := "closure-origin-selected-kind, semantic-value-at-abi") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ProjectedValue") (autoDeps := false)
The selected value occurs in the argument row at the position of the
returned parameter. It inhabits the kind recorded for that parameter.
:::

:::theorem "closure-origin-callee-weaken" (parent := "execution") (uses := "closure-origin-callee") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.SaturatedCallee.mono") (autoDeps := false)
A saturated callee also establishes any consequence of its postcondition.
:::

:::proof "closure-origin-callee-weaken" (uses := "closure-origin-callee")
Reuse the execution on the same inputs. Apply the implication to its
postcondition at the actual runtime, result, store and witness.
:::

:::theorem "closure-origin-projection" (parent := "execution") (uses := "closure-origin-selected-kind, semantic-value-at-abi, closure-origin-callee, closure-origin-safe") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.projection_saturated_callee") (autoDeps := false)
In a supported caller, a resolved
projection satisfying the safety condition meets the callee premise.
The resulting runtime is the one at entry and the returned value is
the selected parameter. The value inhabits the kind found in the
parameter table.
:::

:::proof "closure-origin-projection" (uses := "closure-origin-generated, closure-origin-checked, closure-origin-local, closure-origin-semantic, closure-origin-lookup, closure-origin-typed, closure-origin-body, closure-origin-one")
Recover the generated row and align its parameter kinds with
validation. The typed argument bindings at entry give the semantic kind
at the very same lookup that identifies the physical parameter local.
Construct the physical entry frame.
For the body proof, keep the generated locals and use the caller's
cache list. This gives coherent contexts and leaves the returned
variable's lookup unchanged. The store, witness and
header capacity are unchanged during the body.
:::

:::theorem "closure-origin-projected" (parent := "execution") (uses := "closure-origin-witness, closure-origin-safe, concrete-runtime-relation, closure-origin-room") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.reconstructed_projection_dispatch") (autoDeps := false)
When the observed body returns a parameter, the saturated dispatch
simulation determines the result. Given the matcher, absence of an
object gap, projection safety and the caller's state and layout
conditions, assume room for the resolved captures. The continuation
gets that binding in the runtime after taking the closure. The
witness is unchanged and the target
execution state retains its allocation reserve.
:::

:::proof "closure-origin-projected" (uses := "closure-origin-simulation, closure-origin-projection")
Instantiate the dispatch postcondition with equality of the runtime
and witness, lookup of the returned value and preservation of the
execution state. The projection proof discharges
the callee premise. Transport the lookup to the observed environment.
:::

:::theorem "closure-origin-positive" (parent := "execution") (uses := "return-post") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ProjectionExample.saturatedClosureCandidate_positive") (autoDeps := false)
With both parameters classified as general objects, the two-argument
projection applied to the same tagged two twice has a matcher for one
capture. The source returns two and the generated Wasm export returns
word five with no host failure and a related released closure.
:::

:::proof "closure-origin-positive"
Evaluate the source, compiler and target on the concrete program.
Read back the released header and descriptor, and construct the runtime
witness and the tagged return relation.
:::


# A saturated call from a named export
%%%
tag := "closure-projection-export"
%%%

The {bpref "closure-origin-named"}[export theorem] follows the first
allocation through a sequence of ownership changes. A saturated call
uses the original closure once. In contrast, the
{bpref "unified-reuse-closure-pap-rc-return"}[short application]
needs another allocation to store the enlarged prefix. The two
executions share the {bpref "unified-reuse-closure-pap-rc-prefix"}[creation proof].

:::theorem "closure-origin-position" (parent := "execution") (uses := "source-runtime-model") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.lookup_bindParams_value_iff") (autoDeps := false)
Bind an argument array to parameters with distinct identifiers.
Lookup returns a given value exactly when the identifier and value
occur at the same index in the two arrays. For a saturated closure
call the argument array consists of the captures followed by the
arguments supplied at the call site.
:::

:::proof "closure-origin-position" (uses := "named-entry-binding-domain, named-entry-arguments, named-entry-arity")
The binding domain locates the parameter. The rows have equal length,
and distinct identifiers ensure that the value at that index survives
later bindings. Reading the same index proves the converse.
:::

:::theorem "closure-origin-four" (parent := "execution") (uses := "finite_machine_steps") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.execSteps_same_count, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.projection_source_four, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.projection_source_four_iff") (autoDeps := false)
Given a successful take and lookup, the projection call reaches the
continuation in exactly four source steps with its caller frames and joins
restored and the result bound. This determines the state at step four.
:::

:::proof "closure-origin-four" (uses := "closure-origin-bracket, source-run-prefix")
Insert the single variable return between entry and resumption.
The runner at fuel four exposes the unique endpoint of the four
advances for this external implementation.
:::

:::theorem "closure-origin-assemble" (parent := "execution") (uses := "source-runtime-model") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.projection_resolution") (autoDeps := false)
A live selected closure with known target, parameter kinds, full
arity and compatible directional argument and result refinements has
a resolution at that target and body.
:::

:::proof "closure-origin-assemble" (uses := "named-entry-arity")
Saturation and the length equations for compiled and evaluated
arguments give the exact arity required by parameter binding. Use the
binding and the given table and cell equations to form the resolution.
:::

:::theorem "closure-origin-evalargs" (parent := "execution") (uses := "source-runtime-model") (lean := "FirBlueprint.Targets.evaluatedArguments") (autoDeps := false)
When source argument evaluation succeeds, each operand evaluates to
the value at the same position in the result. Repeated variables and
erased arguments each occupy a position.
:::

:::proof "closure-origin-evalargs"
Read the successful array traversal as a list traversal and pair each
operation with its result in order.
:::

:::theorem "closure-origin-fresh" (parent := "execution") (uses := "source-runtime-model") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.evalArg_bind_unchanged, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.evalArgs_bind_unchanged, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.evalArg_mem_of_evalArgs_ok, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.evalArgs_fvar_fresh_of_lookup_none, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.evalArgs_bind_of_lookup_none, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.lookup_none_of_bindParams") (autoDeps := false)
Binding the fresh closure leaves an already successful argument
evaluation unchanged if the name was absent. A name outside the entry
parameter list is absent after successful parameter binding.
:::

:::proof "closure-origin-fresh" (uses := "closure-origin-evalargs, named-entry-binding-domain")
Every variable read by the old evaluation had a binding, so it
differs from the fresh name. Erased arguments do not read a name.
Use the domain of the parameter binding to rule out a lookup of the fresh name.
:::

:::theorem "closure-origin-partial" (parent := "execution") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.partial_prefix_compatible") (autoDeps := false)
Compiling partial arguments produces as many descriptor kinds as
arguments. They are compatible with the matching parameter prefix.
:::

:::proof "closure-origin-partial"
Follow the zipped compiler fold and recover each individual
compatibility check. The second projection of the zip gives the same
prefix because the compiler checks its length.
:::

:::theorem "closure-origin-precise" (parent := "execution") (uses := "closure-origin-safe") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.declarationParamKind?_of_return, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.parameterKind_at_index_of_return, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.parameterKinds_of_two_param_return, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.projectionSafe_of_return_param, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.projectionSafe_of_two_param_return") (autoDeps := false)
For a variable return, parameters with direct kinds retain them in
the effective parameter row. For either projection of two distinctly
named parameters, if the selected kind refines the declared result,
the effective result equals that kind and projection safety follows.
:::

:::proof "closure-origin-precise" (uses := "closure-origin-kind, closure-origin-identity")
Evaluate parameter classification on a return body. Use the
selected index to identify the local kind. Straight-line result
analysis returns that same kind.
:::

:::theorem "closure-origin-raw" (parent := "execution") (uses := "closure-origin-gap, closure-origin-refinement") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.saturated_apply_callRefinement_iff_no_gap, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.saturated_apply_refinement_iff_no_gap") (autoDeps := false)
At exact saturation, compatibility of the argument suffix and
effective result suffices to reduce both directional refinements to
absence of an object gap. No separate matcher lookup is required.
:::

:::proof "closure-origin-raw" (uses := "closure-origin-criterion, closure-origin-table, closure-origin-admission")
The nonempty suffix makes the capture count strict. Compatibility
therefore supplies the matcher in the target's table. Apply the gap
criterion and identify the effective result by uniqueness.
:::

:::theorem "closure-origin-uniform" (parent := "execution") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.saturated_apply_refinement_of_tobject_slots, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.saturated_apply_refinement_of_tobject_target, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.saturated_apply_refinement_of_homogeneous_tobject, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.saturated_apply_refinement_of_homogeneous_kind") (autoDeps := false)
Compatible arguments and result refine when all object receivers
are general. Compatibility itself follows for general object parameters
and caller result with object inputs and effective result, or when all
lanes have the same kind.
:::

:::proof "closure-origin-uniform" (uses := "closure-origin-raw")
Exclude a gap at every receiving slot. For a uniform signature,
use saturation to establish equal row lengths and check each pair.
:::

:::definition "closure-origin-frame" (parent := "execution") (uses := "physical-value-relation") (lean := "FirBlueprint.Targets.UnifiedFragment.LocalFrame") (autoDeps := false)
A local frame relates each source binding to the value in its Wasm
slot. The parameters and locals together have the length of the
function's binding list. The operand stack is empty. At entry the
caller supplies the parameters in reverse stack order.
:::

:::theorem "closure-origin-layout" (parent := "execution") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.supportedFunction_functionAdapted") (autoDeps := false)
When the target function index is the symbolic row index offset by
the number of imports, adaptation maps the symbolic function to the
function of the supported caller.
:::

:::proof "closure-origin-layout"
Module adaptation maps the function array in order and preserves
the import count. Compare the two lookups at the resulting index.
:::

:::theorem "closure-origin-entry-frame" (parent := "execution") (uses := "closure-origin-frame, physical-value-relation") (lean := "FirBlueprint.Targets.UnifiedFragment.generatedEntryFrame") (autoDeps := false)
For a generated internal declaration, successful parameter binding and
related arguments at the declared kinds give a local frame for the
adapted function. Its parameter count equals the physical input length.
:::

:::proof "closure-origin-entry-frame"
Read the parameter bindings from the generated row. Adaptation preserves
the function signature, so initializing the locals gives the required
length and the related environment at the same function.
:::

:::theorem "closure-origin-input" (parent := "execution") (uses := "concrete-runtime-relation") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.supportedExport_entry") (autoDeps := false)
At this index, related entry arguments and successful binding give
the initial environment relation, the local frame size and the target
argument count.
:::

:::proof "closure-origin-input" (uses := "closure-origin-layout, closure-origin-entry-frame")
Recover the generated declaration and identify the function via
adaptation. Its entry frame gives all three properties.
:::

:::theorem "closure-origin-singleton" (parent := "execution") (uses := "source-runtime-model") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.applyEntry_take_singleton, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.rcPrefix_singleton_steps, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.applyEntry_pap_rc_take_empty") (autoDeps := false)
Starting empty, creation, a checked count schedule and one take
leave exactly one heap entry. Its count drops by one. It is live
precisely when more than one owner remained before the take. Assume
that no capture refers to a heap location.
:::

:::proof "closure-origin-singleton" (uses := "unified-reuse-closure-rc-accounting")
Compute creation at location zero. Follow each count operation on
the singleton heap. On the shared path retention of the captures leaves
the runtime unchanged. On the exclusive path the entry is released.
:::

:::theorem "closure-origin-fuel" (parent := "execution") (uses := "finite_machine_steps") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.projection_entry_execSteps, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.projection_entry_fuel, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.projection_entry_outOfFuel_iff, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.projection_entry_outOfFuel_exists_iff") (autoDeps := false)
Start in any source runtime with a nonempty argument row that binds
successfully. Suppose the body reaches a variable return in a given
number of steps and the final lookup succeeds.
The runner needs exactly three more units of fuel. Smaller budgets
stop on the corresponding prefix of the same execution.
:::

:::proof "closure-origin-fuel" (uses := "source-run-fuel-threshold, source-run-resume, named-entry-arity, named-entry-saturated")
The nonempty inputs bind successfully, so their number is the
positive arity of the declaration. Enter its body in one step.
Append the return step and spend one unit observing the yield.
The general cutoff identifies the saved state at every earlier budget.
:::

:::theorem "closure-origin-export" (parent := "execution") (uses := "return-post") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.generated_projection_export") (autoDeps := false)
Suppose the export has the required number of input words. Given
a related final frame and a compiled local read, lift the final return
through the body to its entry state. This suffices for termination of
the named Wasm export with the corresponding physical value and any
caller stack suffix preserved. The initial source heap may be nonempty.
:::

:::proof "closure-origin-export"
Resolve the local, use the return rule for the exact physical value,
then lift it through the body and apply the export entry rule.
:::

:::theorem "closure-origin-projection-step" (parent := "execution") (uses := "closure-origin-selected-value, concrete-runtime-relation, closure-origin-room") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.compiledProjection_step") (autoDeps := false)
Consider an adapted let that saturates a projection through a closure
in a caller local. Assume a successful source take and room for its
captures, the selected target and compatible argument and result kinds,
the local layout and related states. Four source steps
bind the projected value. Its parameter position selects the same value
from the captures followed by the arguments. The value retains its
parameter kind. The compiled call carries
the continuation proof back to the let with the same reserve.
:::

:::proof "closure-origin-projection-step" (uses := "closure-origin-declaration-check, closure-origin-take, unified-reuse-closure-selection, unified-reuse-closure-compiled-site, closure-origin-assemble, closure-origin-projection, closure-origin-dispatcher, closure-origin-position, closure-origin-four")
Invert the source take to locate the live parent and identify its
captures. Recover the site from compilation of the let and resolve its target.
Use the result check to justify the projection body. Saturated dispatch
supplies the actual result slot, related state and frame guarantee.
The lowered declaration gives distinct parameter names. Read the
position from the actual binding, match the slot to the enclosing let
and compose the continuation with the call.
:::

:::theorem "closure-origin-block" (parent := "execution") (uses := "closure-origin-selected-value, concrete-runtime-relation, unified-reuse-closure-retain-counts") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.compiledPap_rc_project") (autoDeps := false)
A generated partial application, checked count operations and a
saturated projection reach the continuation after five source steps
plus the count schedule. The sole allocation is the parent. Under
the creation, selection, ABI and state conditions, require count room
before allocation. Only a shared parent needs live captures. The continuation
receives the chosen argument with its parameter kind. The remaining count
determines whether the captures acquire extra references.
:::

:::proof "closure-origin-block" (uses := "unified-reuse-closure-pap-rc-prefix, unified-reuse-closure-pap-fresh, unified-reuse-closure-rc-accounting, unified-reuse-closure-rc-cells, unified-reuse-closure-rc-concat, closure-origin-projection-step, unified-reuse-closure-take, unified-reuse-closure-take-frame, closure-origin-older")
Run the creation prefix. The evaluated arguments refer only to
earlier cells. Transfer the capacity bound, justify consumption
at the final owner count and apply the four-step projection result.
Compose both source paths and both frame guarantees.
:::

:::theorem "closure-origin-older" (parent := "execution") (uses := "concrete-heap-relation") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.heapArgumentsBeforeNext") (autoDeps := false)
When the heap and local environment have concrete representations,
every heap reference in the evaluated argument row lies below
the source allocation frontier. This alone does not imply liveness.
:::

:::proof "closure-origin-older" (uses := "closure-origin-evalargs")
A heap argument comes from a variable lookup. Its physical word
identifies a mapped location. The reverse heap relation supplies
a source cell and places it below the frontier.
:::

:::theorem "closure-origin-reapply" (parent := "execution") (uses := "closure-origin-selected-value, concrete-runtime-relation, unified-reuse-closure-reapply-room, unified-reuse-closure-enlarged-live, unified-reuse-closure-child-count") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.compiledPap_rc_reapply") (autoDeps := false)
Create a partial application and call it twice. Both argument rows
are nonempty and together with the captures fill the parameter row
exactly. Each call may follow a sequence of increments and
decrements on its own closure, checked from one owner. The target returns
a parameter. Require ordinary supported lowering, an adapted block,
a selected target and matching dispatch tables. Start in related
states with space for both allocations. Assume the static count bound
and liveness for the captures each shared call retains.

Both closure binders have `object` or `tobject` slots. Each row of
operand kinds refines its slice of the target parameters. The target's
effective result kind refines the final call slot. The selected parameter
kind must refine that result kind, or the final slot must be
`tobject` whenever it is object-like.

The source starts and ends with an empty join environment and no frames.
Eight source transitions plus one per count operation bind the value
at the selected position across all three rows, with the kind recorded
for the parameter. The combined row stays live exactly when all its
older references start live and any parent it captures survives the
first take. Each take consumes one owner. A shared take
increments every ordinary child once per occurrence, including the first
closure if the second call captures it. The compiled block establishes
the caller postcondition whenever the related continuation does.
:::

:::proof "closure-origin-reapply" (uses := "closure-origin-sizes, unified-reuse-closure-enlarged-first, closure-origin-older, unified-reuse-closure-pap-rc-call, unified-reuse-closure-rc-simulation, unified-reuse-closure-rc-transport, unified-reuse-closure-rc-accounting, unified-reuse-closure-take, unified-reuse-closure-rc-cells, closure-origin-projection-step, unified-reuse-closure-take-frame, unified-reuse-closure-rc-concat")
Evaluation and compilation preserve the row lengths. The nonempty last
row means the first call leaves at least one parameter unsupplied.
Separate the count bound and the two liveness implications. Restrict
the count bound to the first row and run the first call.
It supplies the new local, the caller width and the fact that no capture
names the enlarged closure. Therefore changing its count preserves the
count bound and the live flag at each captured address. The checked
balance leaves a positive count. Only a shared second receiver needs
live captures. Apply the projection step. Each lookup at a captured
address preserves its live flag through the last take. Compose the
lookup effects, the source paths and the Wasm continuation proofs.
:::

:::theorem "closure-origin-selected-export" (parent := "execution") (uses := "closure-origin-selected-value, physical-value-relation, concrete-runtime-relation, concrete-export-termination, return-post") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ProjectedValue.exported") (autoDeps := false)
Suppose the exported word represents the selected value and the final
runtime is related and free of failure. If the projected parameter kind
refines the promised kind, the exact return satisfies the public result
condition with the same caller suffix.
:::

:::proof "closure-origin-selected-export" (uses := "closure-origin-exact-post, closure-origin-represented-return")
Read the parameter kind from the selection evidence. Refinement gives
the required source type. Transport the existing representation at
the final store of the exact execution.
:::

:::theorem "closure-origin-reapply-frame" (parent := "execution") (uses := "closure-origin-frame, closure-origin-selected-value, concrete-runtime-relation, unified-reuse-closure-reapply-room, unified-reuse-closure-enlarged-live, unified-reuse-closure-child-count, physical-value-relation, return-post") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.compiledPap_rc_reapply_from_frame") (autoDeps := false)
Start with a supported export, a bound nonempty input row, the matching
entry frame and the target argument count. Assume the conditions of the
two-call block, including room for both allocations and erased values in
void capture positions. The export returns the selected argument at
eleven steps plus both schedules, with the block's exact heap effects.
It preserves every caller suffix and satisfies the public return condition
when the selected parameter kind refines the result kind.
:::

:::proof "closure-origin-reapply-frame" (uses := "closure-origin-selected-export, closure-origin-slots, closure-origin-counted-slot, unified-reuse-closure-pap-operands-void, closure-origin-reapply, closure-origin-fuel, closure-origin-export")
Resolve the first two destinations at entry. The residual alignment
after the first call supplies the final destination across the second
count sequence. Normalize void operands and run the two-call block in
the supplied frame. Invocation, return and observation add three steps
to the block's eight and the count edits. Read the final local and lift
the result through the export using the selected parameter kind.
:::

:::theorem "closure-origin-reapply-export" (parent := "execution") (uses := "closure-origin-selected-value, concrete-runtime-relation, unified-reuse-closure-reapply-room, unified-reuse-closure-enlarged-live, unified-reuse-closure-child-count, physical-value-relation, return-post") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.compiledPap_rc_reapply_return") (autoDeps := false)
Suppose an ordinary supported export creates a partial application,
underapplies it, saturates the result and returns the selected parameter.
Both calls may have checked count schedules. Assume the selection,
operand, result and layout conditions of the two-call block,
including erased values in void capture positions. Require the adapted
function index, nonempty bound arguments with related inputs, and an
initial runtime represented by the store with space for both allocations.
Assume the static count bound even for transfers. Each shared receiver
also needs live captures.

The exact source fuel threshold is eleven plus the lengths of both
schedules. Below it the runner exhausts its fuel. At or above it the
source returns the argument at the selected position across the three
rows. The Wasm export returns its physical representation above any
caller stack suffix. The final state retains the block's lookup facts
for both parents and every older address. The combined row is live
exactly under the block's survival condition. When the selected
parameter kind refines the effective result kind of the export,
every suffix also admits the public return condition at that kind.
:::

:::proof "closure-origin-reapply-export" (uses := "closure-origin-input, closure-origin-reapply-frame")
Recover the frame and argument count from the related inputs and
adapted function index. Apply the prepared frame result at this store.
The initial heap may already contain objects.
:::

:::theorem "closure-origin-emptycapture" (parent := "execution") (uses := "concrete-heap-relation") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.noHeapCaptures_of_empty") (autoDeps := false)
Even if the concrete heap stores promoted tags, a related environment over an empty source heap cannot supply a source heap location to the capture array.
:::

:::proof "closure-origin-emptycapture" (uses := "closure-origin-older")
The empty heap has frontier zero. No location is smaller.
:::

:::theorem "closure-origin-named" (parent := "execution") (uses := "closure-origin-selected-value, return-post, closure-origin-frame") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.compiledPap_rc_projection_return, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.compiledPap_rc_projection_from_frame") (autoDeps := false)
A supported export that saturates a projection returns the selected
argument on both machines and records its parameter kind. The source
needs exactly eight units of fuel
plus the length of the accepted count schedule. The target preserves
the caller's stack suffix and represents the exact singleton heap.

Assume nonempty bound arguments, the checked operands, directional
ABI conditions and enough space. At a prepared store the proof takes an
entry frame and the physical argument count. The store may already
represent tags. It must refine the empty source runtime, agree with the
generated closure tables and satisfy closure ABI alignment. At the
initial store, related arguments and the aligned index suffice for entry.
:::

:::proof "closure-origin-named" (uses := "closure-origin-slots, closure-origin-input, closure-origin-emptycapture, unified-reuse-closure-pap-initial, unified-reuse-closure-pap-operands-void, closure-origin-block, closure-origin-singleton, closure-origin-four, closure-origin-fuel, closure-origin-export")
Read both result slots from the supported function. The entry frame
excludes earlier heap captures because the source heap is empty.
The block proof determines the returned slot. Compare its source prefix
with the singleton execution at the same step count to identify the
entire runtime. Finish with the source fuel and Wasm export rules.

For an arbitrary supported export at the initial store, use the index
equation to recover the entry frame. The byte bound establishes the
remaining store and alignment conditions.
:::


# From compilation to a returned closure or input
%%%
tag := "closure-projection-pipeline"
%%%

Which assumptions can a caller discharge just by compiling the program?
First recover the generated export and its local variables. Then connect
the accepted operands to the actual arguments. If the caller supplies too
few arguments, it gets a larger closure. If the call saturates a projection,
it gets one of the arguments back.

:::theorem "named-entry-lowered" (parent := "execution") (uses := "generated-declaration-row, declaration-support-check") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.canonical_generated_row") (autoDeps := false)
Successful lowering gives unique declaration names. Take any name
that resolves to a code declaration with a classified result.
Lowering and adaptation select a generated row and the export
index for that name. The context has the function bindings and
program cache, with no active joins or candidate filter.
:::

:::proof "named-entry-lowered"
Recover the declaration name from lookup. Locate the declaration in
the lowered functions and use its result classification to select
the single result slot. The generated row identifies the bindings
and adapted export index. For a checked compilation,
{bpref "unified-compilation-equations"}[the compiler equations]
supply the required lowering and adaptation.
:::

:::theorem "closure-origin-canonical" (parent := "execution") (uses := "supported-export-package, closure-flow-check") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.canonical_generated_export") (autoDeps := false)
Assume safe closure flow, successful ordinary lowering, adaptation and
host resolution. A code declaration with a classified result selects a
generated row and a supported export together. Both select the same
target function and effective result kind. The context has the exact
function bindings, no joins, the program cache and no candidate filter.
The target index adds the import count to the symbolic index.
:::

:::proof "closure-origin-canonical" (uses := "named-entry-lowered")
Use the exact generated row and its export index. Closure flow
completes the program support check. Host resolution supplies
import and call alignment for that same module.
:::

:::theorem "closure-origin-count-alignment" (parent := "execution") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.rcPrefix_alignment") (autoDeps := false)
A sequence of reference count edits preserves the alignment of
all remaining binder slots.
:::

:::proof "closure-origin-count-alignment"
Neither an increment nor a decrement contributes a binder.
Induction on the sequence preserves the list of local updates.
:::

:::theorem "closure-origin-counted-slot" (parent := "execution") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.rcPrefix_call_slot") (autoDeps := false)
Suppose the remaining local layout is aligned at a sequence of count
operations followed by a closure call. If the result type has a checked
ABI kind, the destination resolves to a local of that kind. The layout
after the call is still aligned for the rest of the caller.
:::

:::proof "closure-origin-counted-slot" (uses := "closure-origin-count-alignment")
Pass local alignment through the count operations.
Use the effective kind of the call to read its destination and pass
the remaining local alignment to the continuation.
:::

:::theorem "closure-origin-slots" (parent := "execution") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.projection_generated_slots") (autoDeps := false)
In a supported function, the slots for a partial application and the
result of calling it have their checked kinds, even with count operations
in between. The continuation retains its local alignment.
:::

:::proof "closure-origin-slots" (uses := "closure-origin-counted-slot")
Resolve the first binding at the function root. Apply the call rule to
the remaining layout after that binding.
:::

:::theorem "closure-origin-operands" (parent := "execution") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.compiled_capture") (autoDeps := false)
For a supported caller starting with a partial application,
the named target determines a compiled capture prefix and its
field kinds. The prefix is strictly shorter than the parameter
list, regardless of what follows the binding.
:::

:::proof "closure-origin-operands" (uses := "unified-reuse-closure-pap-compile")
Read the first binding from the adapted body. Invert its lowering
and identify the target by the declaration lookup. This also
retains the compiler's treatment of void positions.
:::

:::theorem "closure-origin-direct" (parent := "execution") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.direct_projection_parameters, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.direct_projection_effective_result") (autoDeps := false)
For a direct parameter return, general object parameters keep their
declared kinds. If the declared result also has the general object kind,
so does the effective result.
:::

:::proof "closure-origin-direct" (uses := "closure-origin-precise, closure-origin-identity")
No parameter is forwarded to an erased position. Every successful
result lookup finds the common kind. A missing lookup leaves the
declared result in force.
:::

:::theorem "closure-origin-value-prefix" (parent := "execution") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.value_parameter_not_void, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.value_prefix_void_vacuous") (autoDeps := false)
If the fixed arguments all go to parameters with a declared value
kind, every condition restricted to void positions holds vacuously.
Later parameters can have any kind.
:::

:::proof "closure-origin-value-prefix"
A successful value classification excludes a void slot. For each
fixed argument, read its parameter from the prefix of the declaration.
:::

:::definition "closure-origin-bound-locals" (parent := "execution") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.LocalsBound") (autoDeps := false)
A source environment covers a table of local kinds if every variable
with a kind in that table has a value in the environment. Coverage
alone says nothing about the representation of that value.
:::

:::theorem "closure-origin-bindable" (parent := "execution") (uses := "closure-origin-bound-locals") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.LocalsBound.of_bindParams, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.LocalsBound.insert") (autoDeps := false)
Binding parameters covers the classified parameter locals. Extending
both the table and the environment preserves coverage for any value,
even when the new binding shadows an old one.
:::

:::proof "closure-origin-bindable" (uses := "named-entry-binding-domain, closure-origin-kind")
Trace each original kind lookup back to a parameter and use the
domain of parameter binding. After insertion, the new name has a
value by construction. All other names keep their earlier values.
:::

:::theorem "closure-origin-validation" (parent := "execution") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.focus_of_rcPrefix, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.supportedLetDeclKind?_pap_inv, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.supportedLetDeclKind?_fvar_inv") (autoDeps := false)
Validation passes the same local table through any prefix of
reference count edits. A partial application or a call through
a variable exposes its declared result kind and its operand check.
:::

:::proof "closure-origin-validation"
Each count edit checks its continuation in the original table.
Invert the two binding rules in the table where each one occurs.
:::

:::theorem "closure-origin-scope" (parent := "execution") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.supportedPartialApply_mapM_supportedArgKind?, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.supportedClosureCall_mapM_supportedArgKind?, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.findLocalKind?_of_mapM_supportedArgKind?") (autoDeps := false)
Supported partial applications and closure calls classify every
operand in their respective local tables. Each variable in a
classified row has a kind in the table used for that row.
:::

:::proof "closure-origin-scope"
Invert each support check. A successful traversal yields a
successful lookup for each variable, including repeated occurrences.
:::

:::theorem "closure-origin-evaluate" (parent := "execution") (uses := "closure-origin-bound-locals") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.evalArgs_ok_of_lookup, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.LocalsBound.evalArgs") (autoDeps := false)
An operand row evaluates whenever all its variables resolve. In
particular, every classified row evaluates in any environment
covering the local table used to classify it.
:::

:::proof "closure-origin-evaluate" (uses := "closure-origin-scope")
A variable reads its value by coverage. An erased operand succeeds
without a lookup. Lift these successes through the traversal of the
row in source order.
:::

:::theorem "closure-origin-entry-kinds" (parent := "execution") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.validated_entry_locals") (autoDeps := false)
In a supported function, every parameter lookup made by validation
agrees with the generated local and its kind.
:::

:::proof "closure-origin-entry-kinds"
Read the bindings from the lowered declaration. Lowering reverses
the list of parameter bindings. Distinct names preserve the lookup
under reversal, and the remaining locals follow the parameters.
:::

:::theorem "closure-origin-actual" (parent := "execution") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.projection_argument_objects, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.entry_parameter_getLocal") (autoDeps := false)
The parameter at any given index has its declared effective kind in
the generated function. Independently, compiling a row of variables
that resolve to object-like locals gives only object-like kinds.
:::

:::proof "closure-origin-actual" (uses := "closure-origin-declaration-check, closure-origin-entry-kinds, closure-origin-semantic, closure-origin-kind")
Identify the validated parameter list with the semantic list and
select the indexed binding. For the second claim, follow the compiler
through the variable lookups in the given context.
:::

:::definition "closure-origin-checked-locals" (parent := "execution") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.CheckedLocals") (autoDeps := false)
At a position in the source code, keep the table used by the
validator. Its current variables agree with the compiler's slots,
and each remaining binding has a slot at its effective kind.
:::

:::theorem "closure-origin-local-step" (parent := "execution") (uses := "closure-origin-checked-locals") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.CheckedLocals.entry, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.CheckedLocals.step, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.CheckedLocals.counts") (autoDeps := false)
A supported function starts with checked locals. A binding supplies
its validated kind, the destination slot and checked locals for the
continuation. Count edits leave the table unchanged.
:::

:::proof "closure-origin-local-step" (uses := "closure-origin-declaration-check, closure-origin-entry-kinds, closure-origin-count-alignment, closure-origin-validation")
Pair the initial body check with the parameter slots and residual
alignment. At a binding, the validated kind is the effective kind.
Read its slot and insert that same kind into the current table.
For count edits, advance both validation and alignment.
:::

:::theorem "closure-origin-argument-kinds" (parent := "execution") (uses := "closure-origin-checked-locals") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.CheckedLocals.capture, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.CheckedLocals.call") (autoDeps := false)
At any checked binding, classify the operands before inserting
the new result. For a call through a variable, argument compilation
produces exactly that row of kinds. The rule also covers the empty
row used to copy a local.
:::

:::proof "closure-origin-argument-kinds" (uses := "closure-origin-local-step, closure-origin-validation, closure-origin-scope")
Recover the declaration kind and the supported operands from
the binding check. Agreement on the current locals compiles the
call arguments directly. Keep the extended table for the next step.
:::

:::theorem "closure-origin-suffix" (parent := "execution") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.object_parameter_slice, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.homogeneous_slice_refines") (autoDeps := false)
A row of object arguments refines an equally long interval of general
object parameters. If the effective kinds in a prefix are all general
objects, this holds for every interval inside that prefix.
:::

:::proof "closure-origin-suffix"
Read the effective kind at each index from the declaration's parameter
map. Pair the supplied kinds with that interval and check refinement
at each position. No later parameter enters the comparison.
:::

:::theorem "closure-origin-local-argument" (parent := "execution") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.compileArgs_local") (autoDeps := false)
If the compiler resolves a local to a slot and an ABI kind, compiling
the singleton argument row emits just the read and returns that kind.
:::

:::proof "closure-origin-local-argument"
Use the compiler equation for one local argument and evaluate one step
of the argument fold from the empty instruction and kind rows.
:::

:::theorem "closure-origin-sizes" (parent := "execution") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.compileArgs_size_of_ok, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.pipelineArity_eval_compile_iff") (autoDeps := false)
With successful evaluation, compilation and parameter classification, saturation by source array sizes is equivalent to saturation by the capture and ABI row sizes.
:::

:::proof "closure-origin-sizes"
Follow the compiler fold, which appends one kind per source argument. Use length preservation of evaluation and parameter classification.
:::

:::theorem "closure-origin-unbound" (parent := "execution") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.pipeline_entry_pap_fresh") (autoDeps := false)
The closure binder is absent from the environment obtained by binding the supported caller's parameters.
:::

:::proof "closure-origin-unbound" (uses := "closure-origin-declaration-check, closure-origin-fresh")
The caller's declaration check separates the new binder from every
parameter. Apply the absence rule for parameter binding.
:::

:::theorem "closure-origin-void" (parent := "execution") (uses := "semantic-value-at-abi, source-runtime-model") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.validated_argument_value, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.validated_void_captures") (autoDeps := false)
In a typed environment, each successfully read operand has its
validated kind. If the fixed operands at void parameters have
erased kind, each evaluates to the erased source value. An erased
literal and a variable bound at erased kind both qualify.
:::

:::proof "closure-origin-void" (uses := "closure-origin-fresh")
Read each operand from the successful evaluation of the row. A
literal gives the erased value directly. For a variable, combine
its local kind with its actual binding. The only value of erased
kind is the erased value.
:::

:::theorem "closure-origin-fields" (parent := "execution") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.validated_capture_kinds") (autoDeps := false)
Suppose validation agrees with the generated locals and classifies
the fixed arguments. At void positions require erased kind. Then
successful partial compilation records exactly those source kinds
as the capture descriptor.
:::

:::proof "closure-origin-fields" (uses := "unified-reuse-closure-void-read, unified-reuse-closure-void-normalized")
Normalize the fixed row. This preserves the source kinds even when
a variable read becomes a literal. Agreement on locals identifies
the ordinary compile of the normalized row with those kinds. Its
instructions and kinds are exactly the ones emitted by the partial
compiler.
:::

:::definition "closure-origin-row-fit" (parent := "execution") (uses := "closure-origin-gap") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.CallRowFits") (autoDeps := false)
Check each fixed operand at a void parameter before binding the
closure. It must have erased kind in the caller's parameter environment.
The fixed kinds must have no object gap with the parameter prefix.
For example, a tagged input fits a tagged parameter. A general object
input gives too little information, even if its current value is a tag.
Check the supplied arguments after binding the closure. Their kinds
must refine the parameter interval starting at the capture count.

The comparisons use successful source lookups. A separate support
argument establishes that the lookups succeed.
:::

:::theorem "closure-origin-object-row-fit" (parent := "execution") (uses := "closure-origin-row-fit") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.object_call_row_fits") (autoDeps := false)
Suppose the input kinds and the parameter kinds reached so far are
general objects. Any row of variables then fits at the capture count
if the two rows together fit within the arity.
:::

:::proof "closure-origin-object-row-fit" (uses := "closure-origin-kind, closure-origin-suffix, closure-origin-value-prefix, closure-origin-coarse")
No fixed parameter is void or requires a precise object.
Trace each successful lookup
to the binder or an input parameter. Its kind is object-like.
Compare the supplied kinds with the corresponding interval of
general object parameters.
:::

:::theorem "closure-origin-object-operands" (parent := "execution") (uses := "closure-origin-checked-locals, closure-origin-row-fit") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.classified_call_operands") (autoDeps := false)
Consider a supported caller with related inputs. It creates a partial
application, makes count edits and uses the closure with an argument
row that may be empty. If the rows fit at the capture count, both compile.
The fixed row evaluates on entry. The supplied row evaluates after
binding any receiver value, including a closure at a nonzero address.
Their kinds refine the corresponding parameter intervals,
and the closure binder is fresh in the input environment. The checked
table for the continuation includes the new result slot.
:::

:::proof "closure-origin-object-operands" (uses := "closure-origin-unbound, closure-origin-operands, closure-origin-local-step, closure-origin-semantic, closure-origin-bindable, closure-origin-evaluate, unified-reuse-closure-pap-parameters, closure-origin-argument-kinds, closure-origin-related-inputs, closure-origin-void, closure-origin-partial, closure-origin-fields, closure-origin-diagnosis, closure-origin-sizes")
Identify the parameter table at entry. Follow the partial application
and count edits to the call. Binding the parameters
covers the first table. Insert the receiver to cover the second.
The represented inputs type the first environment, so a capture at a void
position evaluates to the erased value. The compiler establishes
compatibility of the fixed prefix. Its field kinds agree with the
source row, so the absence of an object gap gives refinement. Read
the supplied kinds from the validated caller and compare them at
the actual capture count.
:::

:::theorem "closure-origin-call-entry" (parent := "execution") (uses := "supported-export-package, closure-origin-row-fit, closure-origin-checked-locals, closure-origin-frame, physical-value-relation") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.checked_call_entry") (autoDeps := false)
Consider an ordinary checked compilation with whole-program closure
flow. A named caller creates a partial application at a `tobject`
binder, performs count edits and applies that binder. Given the entry
and target lookups, declared input and result kinds, related inputs
and the row fit at the capture count, obtain the supported export,
compiled operands, entry frame and target argument count together.
The checked locals for the continuation include both new bindings.
:::

:::proof "closure-origin-call-entry" (uses := "named-entry-generated, closure-origin-object-operands, closure-origin-entry-frame")
Keep the generated declaration selected by the export. Classify the
operands in its context and use the resulting parameter binding to
initialize that same declaration's frame. The continuation can return
the result or apply it again.
:::

:::theorem "closure-origin-two-sizes" (parent := "execution") (uses := "abi-kinds-and-carriers") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.twoClosure_allocationBytes") (autoDeps := false)
Suppose the evaluated captures, compiled arguments and parameter row
come from the same partial application. If the field count agrees with
the fixed row and both rows fit within the arity, the two allocation
sizes are determined by the fixed length and the combined length.
The remaining reserve is unchanged.
:::

:::proof "closure-origin-two-sizes" (uses := "closure-origin-sizes, closure-origin-evalargs")
Evaluation and compilation preserve the two lengths. Extracting their
prefix from the parameter row takes exactly their sum.
:::

:::definition "closure-origin-binder-uses" (parent := "execution") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.binderUses") (autoDeps := false)
Count the supplied variables whose names match the closure binder.
Every occurrence counts. Erased arguments contribute zero.
:::

:::theorem "closure-origin-fresh-count" (parent := "execution") (uses := "concrete-heap-relation, closure-origin-binder-uses, unified-reuse-closure-retains-location") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.freshArgumentCount, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.freshBinder_mem_iff") (autoDeps := false)
After binding a new allocation in a represented environment, the
number of references to its address among the evaluated arguments
equals the number of occurrences of its binder. The address occurs
exactly when that count is positive. Older heap cells and shadowed
names are allowed.
:::

:::proof "closure-origin-fresh-count" (uses := "closure-origin-evalargs, closure-origin-older, unified-reuse-closure-count-zero")
Follow the evaluation of each argument. A matching name reads the new
address. Every other variable still reads the old environment, where
any heap reference lies strictly below the allocation frontier.
:::

:::theorem "closure-origin-returned-slot" (parent := "execution") (uses := "closure-origin-checked-locals, abi-lean-compatibility") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.CheckedLocals.returned") (autoDeps := false)
When a checked return reads the most recently bound local, the slot kind
is compatible with the declared result of the enclosing function. This
holds even if lowering selected a more precise result.
:::

:::proof "closure-origin-returned-slot" (uses := "closure-origin-result-kind, closure-origin-typed")
Return validation identifies the local and checks it against the effective
result. The last insertion determines the lookup. If the declaration and
the effective result differ, the declaration accepts the full object family.
:::

:::theorem "closure-origin-return-shape" (parent := "execution") (uses := "semantic-value-at-abi, abi-lean-compatibility") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry.compatible_return_iff") (autoDeps := false)
Take a source value typed at a slot compatible with the expected kind.
To inhabit the expected kind, the value must be a heap reference when
that kind is heap-only and a tag when it is tag-only. These two implications
suffice for every ABI kind.
:::

:::proof "closure-origin-return-shape" (uses := "closure-origin-diagnosis")
Directional refinement transports the typing directly. If refinement fails,
compatibility leaves only the two precise object kinds. Invert the value
typing for the necessary shape and use its constructor for sufficiency.
:::

:::theorem "closure-origin-compatible-export" (parent := "execution") (uses := "return-post, concrete-export-termination, physical-value-relation, abi-lean-compatibility") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.compatible_export_iff") (autoDeps := false)
Suppose an export returns an exact word and stack suffix in a related
store with a clear failure channel. The word represents the source value
at a compatible slot. The public postcondition at the expected kind holds
exactly when a heap-only result gets a heap reference and a tag-only result
gets a tag. Scalars and the general object kind need no additional evidence.
:::

:::proof "closure-origin-compatible-export" (uses := "closure-origin-exact-post, closure-origin-represented-return, closure-origin-return-shape")
Evaluate the postcondition at the exact store and stack. The represented
word gives the source typing at the slot. Apply the shape criterion to
the remaining obligation at the expected kind.
:::

:::theorem "closure-origin-short-export" (parent := "execution") (uses := "return-post, concrete-runtime-relation, physical-value-relation, closure-origin-binder-uses, closure-origin-row-fit") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.checked_underapplication_return") (autoDeps := false)
Start with a checked ordinary compilation, safe closure flow and a
nonempty row of related inputs. The caller creates a partial
application, performs a valid count schedule, supplies a nonempty
argument row and returns the resulting closure. The two rows fit at
the capture count and together leave at least one parameter unused.
Either row can contain scalars. The remaining parameters and the
callback result need no extra restriction.

Under the arity, import and space bounds, the source returns at exactly
seven steps plus the schedule length. The Wasm export returns a related
closure and preserves the caller's stack suffix. Its public return
condition holds precisely when the declared result does not require a tag.
The captures are live exactly when the supplied row omits the
parent or the count schedule leaves it more than one owner. A subsequent
host match can also succeed after the parent dies. It suffices to
check the count bound only for a surviving captured parent.
:::

:::proof "closure-origin-short-export" (uses := "closure-origin-returned-slot, closure-origin-compatible-export, closure-origin-call-entry, closure-origin-two-sizes, unified-reuse-closure-pap-rc-return, closure-origin-fresh-count")
Keep the generated row when selecting the export. Its parameter
bindings and the related inputs give the entry frame and argument count.
Compare the combined length of both argument rows with the arity.
The call stops before entering the callback. Use the named return
theorem, then count references to the parent directly in the supplied
source arguments. Validation connects the call slot to the declared result.
The new closure is a heap reference, so it meets the heap-only requirement
and cannot be a tag.
:::

:::theorem "closure-origin-short-control" (parent := "execution") (uses := "return-post") (tags := "program-instance, retain-control") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ShortCall.self_return") (autoDeps := false)
Consider a three-argument callback with an unreachable body.
Capture the first input and pass the closure as its own argument.
For every pair of representable immediate inputs the checked program
returns a closure containing that input and the parent address.
Keeping an extra owner makes the source take eight steps and leaves
the parent live. Without it the source takes seven steps and releases
the parent. Both exports preserve any caller suffix, meet the general
object return condition and pass the next closure match.
:::

:::proof "closure-origin-short-control" (uses := "closure-origin-short-export, closure-origin-pairing, closure-origin-object-row-fit")
Evaluate the compiler in both cases. Relate the two inputs and use
the general object kinds to establish the argument condition. The
supplied row mentions the parent once. Apply the short call theorem
to read off its liveness and the successful match separately.
:::

:::theorem "closure-origin-result-kind" (parent := "execution") (uses := "abi-kinds-and-carriers") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.effectiveDeclarationResultKind?_of_abiKind?") (autoDeps := false)
If a declaration has a single result kind, the compiler selects a
result kind that refines it. This applies to any body.
:::

:::proof "closure-origin-result-kind"
The compiler keeps the declared kind unless its analysis finds a more
precise alternative and verifies refinement. Keeping the declared kind
also works because every kind refines itself.
:::

:::theorem "closure-origin-pipeline" (parent := "execution") (uses := "closure-origin-selected-value, return-post, closure-origin-row-fit") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.checked_projection_return, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.checked_projection_return_at") (autoDeps := false)
Start with a checked compilation, safe closure flow and a nonempty
row of related inputs. The caller creates a partial application,
adjusts its count, saturates it with a nonempty argument row and
returns the result of a parameter projection. Both rows fit at the
capture count. The callback's declared result refines the call kind.
Object results use the general object kind at the call. A scalar
can be returned from either row.

Under the count, arity, import and space bounds, the source returns
the selected element at exactly eight steps plus the schedule length.
It inhabits the kind of the projected parameter.
The Wasm export returns a related value and preserves the caller's
stack suffix. This applies at the initial store and at a prepared
store with the same closure tables, alignment and empty source runtime.
The prepared execution also exposes compatibility of the returned local
with the declared result.
:::

:::proof "closure-origin-pipeline" (uses := "closure-origin-returned-slot, closure-origin-call-entry, closure-origin-sizes, closure-origin-result-kind, closure-origin-named, unified-reuse-closure-pap-initial")
The generated row gives the entry frame for the very function selected
by the export. The combined length of the two argument rows establishes
saturation. Compose the compiler's result refinement with the callback's
declared refinement into the call kind. Apply the projection theorem to
that frame. The continuation table gives compatibility for the final
return. At the initial store the space bound supplies the remaining
state conditions.
:::

:::definition "closure-origin-row-offset" (parent := "execution") (uses := "abi-kinds-and-carriers") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.RowFitsAt") (autoDeps := false)
When both lookups succeed, the supplied argument kinds in the
current table must refine the target parameters starting at the
given offset. The offset counts erased positions too.
:::

:::definition "closure-origin-entry-budget" (parent := "execution") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ReapplyEntryBudget") (autoDeps := false)
Suppose the first call passes its own receiver as an argument. The
static count bound charges a surviving receiver for each occurrence
after losing one owner. A shared second call also requires that
the first receiver survive. With no occurrences, both tests hold.
:::

:::theorem "closure-origin-entry-criterion" (parent := "execution") (uses := "closure-origin-binder-uses, closure-origin-entry-budget, concrete-heap-relation, unified-reuse-closure-reapply-room, unified-reuse-closure-enlarged-live") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.reapply_entry_iff") (autoDeps := false)
Start from a represented empty source heap and related locals. Evaluate
the captures. Bind the first closure at address zero and evaluate the
first call arguments. The two-call condition holds exactly when the
count test holds for the number of uses of that binder. The combined
captures remain live exactly when any use implies a surviving owner.
:::

:::proof "closure-origin-entry-criterion" (uses := "closure-origin-older, closure-origin-fresh-count")
Every captured address would precede zero. Only the new binding can
supply address zero, so membership is equivalent to a positive use
count. Substitute that count in the two conditions.
:::

:::theorem "closure-origin-checked-reapply" (parent := "execution") (uses := "closure-origin-row-fit, closure-origin-row-offset, closure-origin-entry-budget, closure-origin-binder-uses, closure-origin-selected-value, physical-value-relation, concrete-runtime-relation, return-post") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.checked_reapply_return") (autoDeps := false)
Consider a checked ordinary export with safe closure flow and nonempty
related inputs. The caller creates a partial application, supplies too
few arguments, saturates the new closure and returns the projection.
Each call follows a checked ownership schedule and supplies a nonempty
row. Check both rows against the actual target. The second starts
after the fixed captures and the first argument row.

Use a `tobject` initial binder, an `object` or `tobject` second binder
and a final slot accepting the declared callback result by refinement.
An object-like final slot must have kind `tobject`. Assume the count
test, bounds on arity and imports and space for both closures.

The exact fuel threshold is eleven plus the lengths of the two
schedules. The selected parameter determines the source result.
Both parent lookups are known, and the combined row survives exactly
when use of the first binder implies that the first receiver survives.
The physical return preserves every caller stack suffix. For a heap-only declaration the public return condition holds exactly
when the value is a heap address. A tag-only declaration requires a
tag. For all other compatible declared kinds the condition holds
unconditionally.
:::

:::proof "closure-origin-checked-reapply" (uses := "closure-origin-call-entry, closure-origin-two-sizes, closure-origin-local-step, closure-origin-argument-kinds, closure-origin-bindable, closure-origin-evaluate, closure-origin-returned-slot, closure-origin-sizes, closure-origin-entry-criterion, unified-reuse-closure-pap-initial, closure-origin-result-kind, closure-origin-reapply-frame, closure-origin-compatible-export")
Keep the generated entry frame. Classify the initial operands and
extend the local table through both bindings. The count operations
preserve this table. Read and compile the final arguments from it.
Their offset follows from the actual sizes of the two earlier rows.

Initialize the heap and translate the count test into the two-call
condition. Use the same frame for both calls at the effective callback
result kind. The final checked slot and the physical return give the precise
criterion at the caller's declared kind.
:::

:::theorem "closure-origin-flow" (parent := "execution") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.projection_flow, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.projection_flow_program") (autoDeps := false)
A nonempty suffix that exactly saturates a partial application passes the closure flow check across the count schedule. The whole program passes when each code body is this caller or a bare return.
:::

:::proof "closure-origin-flow" (uses := "unified-reuse-closure-rc-flow")
Nonemptiness and saturation imply a strict prefix. Record its shape, retain it across the count operations and consume it at the matching call.
:::

:::theorem "closure-origin-live" (parent := "execution") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.pipelineLiveParam_not_erasedOnly, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.pipelineLiveParam_declarationParamKind?") (autoDeps := false)
Supplying an entry parameter as a variable argument to the closure prevents its erasure. It keeps its direct ABI kind.
:::

:::proof "closure-origin-live"
This occurrence rules out uses confined to erased parameters. The preceding count operations preserve that failure of the erasure test.
:::

:::theorem "closure-origin-forward" (parent := "execution") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.namedArgsForwardToErasedParameter_of_return, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.fvarForwardedToErasedParameter_pap_rc_apply_return, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.erasedOnlyParameter_pap_rc_apply_return, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.erasedOnlyParameter_pap_rc_apply_return_of_tobject, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.declarationParamKind?_pap_rc_apply_return_of_tobject") (autoDeps := false)
A partial application of a bare return cannot forward a captured argument to an erased parameter when none of the captured parameter types is an erasure sink. In particular canonical object slots preserve the direct kinds of entry parameters.
:::

:::proof "closure-origin-forward"
Inspect the forwarding test at each captured slot. The target returns immediately, the schedule adds no forwarding, and a call through a variable does not forward to a named parameter.
:::

:::theorem "closure-origin-pairing" (parent := "execution") (uses := "concrete-runtime-relation") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.projection_two_inputs") (autoDeps := false)
Two independently chosen immediate payloads give related source arguments and a reversed Wasm input stack. Distinct parameter names ensure that the first and second lookups return the intended payloads.
:::

:::proof "closure-origin-pairing"
Encode each payload by doubling it and adding one. Bind the two parameters in order and use distinctness to retain the first lookup.
:::

:::theorem "closure-origin-chosen" (parent := "execution") (uses := "closure-origin-position") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.projection_selected_at, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.projection_selected_prefix, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.projection_selected_suffix, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.projection_selected_first, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.projection_selected_second") (autoDeps := false)
When parameter names are distinct, a return witness selects the specified slot. For a pair split after one element it selects the capture or the supplied argument according to the returned parameter.
:::

:::proof "closure-origin-chosen"
Uniqueness fixes the index. Index into the left array below its length and into the right array at the offset above it.
:::

:::theorem "closure-origin-pair" (parent := "execution") (uses := "return-post") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.checked_projection_pair") (autoDeps := false)
In a checked two-declaration object program, capture the first input, adjust the count, supply the second and return either parameter. For every pair of immediate payloads, accepted schedule and admissible import count, the source and Wasm results represent the chosen input. The source fuel cutoff is the schedule length plus eight. The final heap contains only the original closure cell with its remaining count and liveness.
:::

:::proof "closure-origin-pair" (uses := "closure-origin-pipeline, closure-origin-precise, closure-origin-object-row-fit, closure-origin-flow, closure-origin-live, closure-origin-forward, closure-origin-pairing, closure-origin-chosen, closure-origin-fresh")
Derive safe flow and use the two general object kinds to check the argument rows. Bind the two immediate inputs, apply the checked execution result and use freshness to preserve evaluation of the second input. The unique selected position identifies the result. The single allocation fits with zero reserve.
:::

# A compiled program for both projections
%%%
tag := "closure-projection-program"
%%%

The previous result assumes successful compilation. We can now remove
that premise for a concrete pair of programs. Both compile with the
ordinary, unfiltered closure dispatcher. The source checks and the
individual function equations allow any finite count schedule. From
the import table onward we fix one increment followed by one decrement.

:::definition "closure-origin-example" (parent := "execution") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.ty, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.project, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.capture, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.applyPair, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.body, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.entry, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.program, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.schedule") (autoDeps := false)
The caller captures its first object parameter, adjusts the reference count, applies the closure to the second parameter and returns the result. A Boolean selects which parameter the callee returns. The concrete schedule increments once and decrements once.
:::

:::definition "closure-origin-expected" (parent := "execution") (uses := "closure-origin-example") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.projectRow, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.partialOp, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.fieldOp, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.branches, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.dispatch, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.countCode, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.entryRow, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.operations, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.symbolic") (autoDeps := false)
The expected symbolic module has two functions and ten runtime imports. Dispatch tests both declarations at both possible prefix lengths. A single capture layout suffices. These rows specify the output to compare with the production compiler.
:::

:::theorem "closure-origin-classify" (parent := "execution") (uses := "closure-origin-example") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.project_declarationParameterKinds?, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.entry_declarationParameterKinds?, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.project_addDeclarationParams, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.entry_addDeclarationParams") (autoDeps := false)
For every count schedule both functions have two general object inputs. Adding parameters produces their local bindings in reverse order.
:::

:::proof "closure-origin-classify" (uses := "closure-origin-direct, closure-origin-forward, closure-origin-precise")
The projection returns a parameter directly. The caller cannot forward either input to an erased slot. Compute the two parameter folds.
:::

:::theorem "closure-origin-results" (parent := "execution") (uses := "closure-origin-example") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.project_effective_result, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.entry_effective_result") (autoDeps := false)
Both effective result kinds are general objects, independently of the chosen projection and count schedule.
:::

:::proof "closure-origin-results" (uses := "closure-origin-direct")
Use the return rule for the projection. In the caller trace the result calculation through the bindings and the intervening count operations.
:::

:::theorem "closure-origin-validatebody" (parent := "execution") (uses := "closure-origin-example") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.supportedCodeWithJoins_rcPrefix_eq, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.addSupportedDeclarationParams?_entry, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.supportedCodeWithJoins_body, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.supportedCode_body") (autoDeps := false)
The caller body passes the supported code check for every count schedule. The prefix preserves the check when the closure is a general object local.
:::

:::proof "closure-origin-validatebody" (uses := "closure-origin-classify, closure-origin-forward")
Compute the entry locals, check the partial application and exhibit a valid candidate for the supplied operand. Induct over the count operations to keep the environment fixed.
:::

:::theorem "closure-origin-validatepair" (parent := "execution") (uses := "closure-origin-example") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.pair_cache, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.pair_validated") (autoDeps := false)
Neither function introduces a cache entry. Both pass source validation for every schedule, including schedules whose counts would fail during execution.
:::

:::proof "closure-origin-validatepair" (uses := "closure-origin-validatebody, closure-origin-results, closure-origin-unbound, closure-origin-precise")
Count changes preserve scoping, binders, cache collection and the reuse check. Validate the return declaration and use the accepted caller body in the source validator.
:::

:::theorem "closure-origin-localrows" (parent := "execution") (uses := "closure-origin-example, closure-origin-expected") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.collectLocals_body, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.refineNamedCallLocalKinds_body") (autoDeps := false)
The compiler collects exactly two additional caller locals, for the closure and the result. Refinement leaves their order and kinds intact.
:::

:::proof "closure-origin-localrows"
Both traversals skip the count operations and process the two bindings in order.
:::

:::theorem "closure-origin-tape" (parent := "execution") (uses := "closure-origin-expected") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.compileCode_rcPrefix") (autoDeps := false)
Given a general object slot for the closure and compiled code for the continuation, compiling a count prefix prepends its load and runtime call for each operation.
:::

:::proof "closure-origin-tape"
Induct on the schedule, applying the corresponding compiler equation for an increment or decrement.
:::

:::theorem "closure-origin-branches" (parent := "execution") (uses := "closure-origin-example, closure-origin-expected") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.compileClosureDispatch_eq_dispatch") (autoDeps := false)
With the two input rows, effective result kinds and no candidate filter, dispatch has exactly the four specified branches.
:::

:::proof "closure-origin-branches"
Each declaration contributes a branch for a zero-length prefix and one for a single capture. Fold them in declaration order and reload the result local.
:::

:::theorem "closure-origin-functions" (parent := "execution") (uses := "closure-origin-example, closure-origin-expected") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.pair_project_lowered_steps, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.pair_entry_lowered_steps") (autoDeps := false)
For either projection and any count schedule, lowering the two declarations produces the specified symbolic functions.
:::

:::proof "closure-origin-functions" (uses := "closure-origin-classify, closure-origin-results, closure-origin-localrows, closure-origin-tape, closure-origin-branches")
Compile the parameter return. In the caller, use the checked parameter kinds to compile the capture. Insert the exact count sequence before the dispatch chain and return the resulting local.
:::

:::theorem "closure-origin-order" (parent := "execution") (uses := "closure-origin-expected") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.pair_collected, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.pair_wellFormed") (autoDeps := false)
For the balanced schedule, traversal of both functions collects the ten specified runtime operations in first-use order. All ten satisfy the semantic ABI check.
:::

:::proof "closure-origin-order"
Follow the compiler traversal through both arms of each conditional. Membership after insertion determines which operations have already been seen.
:::

:::theorem "closure-origin-lower" (parent := "execution") (uses := "closure-origin-example, closure-origin-expected") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.pair_lowered, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.projection_lowered") (autoDeps := false)
Production lowering of the two-declaration program with the balanced schedule yields the expected module for either projection.
:::

:::proof "closure-origin-lower" (uses := "closure-origin-validatepair, closure-origin-functions, closure-origin-order")
Combine the validation, cache, function and operation equations. Both declarations are code, so every import comes from the ordered runtime operations.
:::

:::theorem "closure-origin-keys" (parent := "execution") (uses := "closure-origin-expected") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.pair_keys, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.pair_names, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.pair_prefix, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.pair_operations") (autoDeps := false)
The operation keys and printed import names are unique. The runtime import prefix and the operation checks both succeed.
:::

:::proof "closure-origin-keys"
Read off the ten keys and their indexed names. Check the signatures in order.
:::

:::theorem "closure-origin-shape" (parent := "execution") (uses := "closure-origin-expected") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.pair_shape") (autoDeps := false)
Given the operation order, key, name, prefix and operation checks, the symbolic module passes the remaining shape checks.
:::

:::proof "closure-origin-shape"
Verify both closure targets and the single descriptor, then check every operation against those tables. Both exports denote functions. There are no initializers, data segments or globals.
:::

:::theorem "closure-origin-valid" (parent := "execution") (uses := "closure-origin-expected") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.pair_valid") (autoDeps := false)
After the shape check, both symbolic functions pass operand stack validation and the empty cache passes initialization checks.
:::

:::proof "closure-origin-valid"
The two projection choices give the same call index. Prove its lookup equations from the imports and declarations, then use them to evaluate the validator on each body.
:::

:::theorem "closure-origin-adapter" (parent := "execution") (uses := "closure-origin-expected") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.pair_adapted") (autoDeps := false)
Each validated symbolic module adapts to a Wasm module accepted by the physical validator.
:::

:::proof "closure-origin-adapter"
Reduce the adapter over the two functions. Establish the exact printed export names and check the resulting module.
:::

:::theorem "closure-origin-resolver" (parent := "execution") (uses := "closure-origin-expected") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.pair_resolved, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.pair_resolved_keys, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.pair_resolved_length") (autoDeps := false)
Each validated module resolves to ten concrete host functions with exactly the specified runtime keys in order.
:::

:::proof "closure-origin-resolver"
Evaluate the resolver on the import prefix. Use preservation of import keys and count to identify the resulting host table.
:::

:::theorem "closure-origin-accepted" (parent := "execution") (uses := "closure-origin-example, closure-origin-expected") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.projection_accepted") (autoDeps := false)
For each projection, checked compilation succeeds and returns the expected symbolic module, a validated target and a concrete host table with ten ordered keys.
:::

:::proof "closure-origin-accepted" (uses := "closure-origin-lower, closure-origin-shape, closure-origin-order, closure-origin-keys, closure-origin-valid, closure-origin-adapter, closure-origin-resolver")
Supply the collector and import checks to the shape proof. Validate the module, adapt it, resolve its imports and substitute all three successful results into the compilation driver.
:::

:::theorem "closure-origin-exact-post" (parent := "execution") (uses := "concrete-export-termination") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.exact_export_post_iff") (autoDeps := false)
Suppose an export terminates with a specified store and a specified word
above the caller's stack suffix. It terminates with any given postcondition
exactly when that condition holds at this store and this entire stack.
:::

:::proof "closure-origin-exact-post" (uses := "concrete-export-termination")
Run both termination claims at a common sufficient fuel. Determinism
identifies the final store and stack. Conversely, reuse each exact run
above the original fuel threshold.
:::

:::theorem "closure-origin-represented-return" (parent := "execution") (uses := "return-post, semantic-value-at-abi, physical-value-relation") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.represented_return_iff") (autoDeps := false)
Assume a related runtime, a clear failure channel and a word representing
the source value at some ABI kind. With this word above the caller's suffix,
the public return condition at the expected kind holds exactly when the
source value inhabits that kind.
:::

:::proof "closure-origin-represented-return" (uses := "physical-value-relation")
A successful return gives a representation at the expected kind, hence a
source value of that kind. In the other direction, use the source kind to
transport the existing representation. Keep the runtime witness and word.
:::

:::theorem "closure-origin-concrete" (parent := "execution") (uses := "closure-origin-trial, return-post") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.checked_export_returns") (autoDeps := false)
Take either projection, any balanced count schedule and two encodable
immediate tags. Assume checked compilation with an import count that fits
the index space. For every external implementation, named execution returns
the selected input at fuel eight plus the schedule length and above, and
runs out below that threshold. The generated main export satisfies the
general object return condition for every provider and caller stack suffix.
:::

:::proof "closure-origin-concrete" (uses := "closure-origin-pair, closure-origin-exact-post")
Apply the pair execution theorem to the two declarations and the given
schedule. Its exact result establishes the public condition using the final
runtime witness, clear failure channel and representation of the selected input.
:::

For the {bpref "closure-origin-example"}[increment followed by a decrement],
the {bpref "closure-origin-accepted"}[accepted module] has ten imports.
One compilation serves all encodable payloads. The
{bpref "closure-origin-concrete"}[schedule theorem] gives a source threshold
of ten. The final call releases the closure.

# Source admission after closure creation
%%%
tag := "closure-admission-after-creation"
%%%

The previous result follows a concrete compilation all the way to its return.
Where can the general simulation rules take over? Start with a two-argument
projection and allow any count schedule that preserves a positive, representable
count. The caller first creates a closure. We separate this step from the
later application so that the last equivalence has a reachable converse.

:::definition "closure-origin-trial" (parent := "execution") (uses := "closure-origin-example") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.source, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.callerContext, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.left, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.right, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.answer, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.args, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.start, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.parameters, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.callerEnv, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.calleeEnv, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.saved, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.liveHeap, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.consumed, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.initialBody, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.counted, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.pending, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.inside, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.yielded, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.resumed, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.finished") (autoDeps := false)
An invocation fixes the projection, two tagged arguments and a schedule that keeps the count positive and representable. It records both environments, the saved caller and the heap before and after transfer. The semantic arguments can be arbitrary tagged values. Encoding them in Wasm will require the immediate payload bound.
:::

:::definition "closure-origin-residual" (parent := "execution") (uses := "closure-origin-trial") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.Residual") (autoDeps := false)
After allocation the machine either has a suffix of the count schedule to execute or is at one of five control points from invocation to the last yield. In the first case, executing the remaining count operations must give the prescribed final count.
:::

:::theorem "closure-origin-allocate" (parent := "execution") (uses := "closure-origin-trial") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.start_step, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.initialBody_step, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.invoke_execSteps") (autoDeps := false)
Entry binds the two arguments in one step. The next step installs a live closure at location zero with count one, capturing the first argument.
:::

:::proof "closure-origin-allocate"
Evaluate the entry lookup, bind the parameters and run the partial application in the empty heap. Neither step calls the external implementation.
:::

:::theorem "closure-origin-changes" (parent := "execution") (uses := "closure-origin-trial") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.incValue_liveHeap, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.decValue_liveHeap, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.counted_inc_next_invariant, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.counted_dec_next_invariant, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.coreStep_counted_inc, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.coreStep_counted_dec") (autoDeps := false)
A successful suffix balance justifies the next count operation. It preserves positivity, the header bound and the balance equation for the tail.
:::

:::proof "closure-origin-changes"
An increment passes the overflow test. A decrement releases fewer references than the current count. Updating the unique live cell leaves its payload and the continuation unchanged.
:::

:::theorem "closure-origin-split" (parent := "execution") (uses := "closure-origin-trial") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.countTrace_steps, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.countTrace_split") (autoDeps := false)
Every split of the schedule exposes a reachable intermediate count, with both a successful prefix balance and the required suffix balance.
:::

:::proof "closure-origin-split"
Factor the count computation at the split. The singleton heap execution lemma takes one transition per operation and gives the same intermediate count.
:::

:::theorem "closure-origin-enter" (parent := "execution") (uses := "closure-origin-trial") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.owners_pos, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.coreStep_counted_nil, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.coreStep_pending") (autoDeps := false)
When the count schedule ends, the application pushes the caller frame. The next step consumes one owner and enters the chosen projection.
:::

:::proof "closure-origin-enter"
Positivity follows from the schedule. The capture is immediate, so taking the closure yields the two arguments in order without retaining any heap descendants. Bind both arguments in the callee.
:::

:::theorem "closure-origin-deliver" (parent := "execution") (uses := "closure-origin-trial") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.lookup_calleeEnv_x, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.lookup_calleeEnv_y, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.lookup_calleeEnv_selected, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.lookupValue_calleeEnv_selected, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.lookup_resumed_r, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.lookup_resumed_r_true, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.lookup_resumed_r_false, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.lookupValue_resumed_r, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.step_inside, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.step_yielded, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.step_resumed, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.step_finished") (autoDeps := false)
The callee yields the chosen parameter. Resumption binds that value in the saved environment, and the final yield returns it with the post-call heap.
:::

:::proof "closure-origin-deliver"
Check the two callee lookups and the fresh caller binding. Evaluate the return, frame pop, second return and terminal observation.
:::

:::theorem "closure-origin-stable" (parent := "execution") (uses := "closure-origin-residual") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.preserve, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.preserve_steps, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.after_allocation") (autoDeps := false)
Every successful transition preserves the residual invariant. Every execution from entry with at least two transitions reaches such a state.
:::

:::proof "closure-origin-stable" (uses := "closure-origin-allocate, closure-origin-changes, closure-origin-enter, closure-origin-deliver")
The empty suffix forces the final count. Otherwise the next operation preserves the suffix equation. Follow the call and return transitions, and exclude a successor of the final yield. Induct on the trace after the first two steps.
:::

:::theorem "closure-origin-attained" (parent := "execution") (uses := "closure-origin-trial") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.reaches_call") (autoDeps := false)
The call itself is reached in exactly two steps plus the length of the schedule.
:::

:::proof "closure-origin-attained" (uses := "closure-origin-allocate, closure-origin-split")
Prepend the entry and allocation transitions to the count trace with empty suffix.
:::

:::definition "closure-origin-cell" (parent := "execution") (uses := "closure-origin-trial") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.ClosureCellShape, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.SingletonClosureRuntime") (autoDeps := false)
A single cell occupies location zero. Its payload is the specified closure, its count fits the header, and the cell is live exactly when that count is positive. Its captured values contain no heap pointers.
:::

:::theorem "closure-origin-ownership" (parent := "execution") (uses := "closure-origin-residual, closure-origin-cell") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.ClosureCellShape.live_eq_decide, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.SingletonClosureRuntime.findCell_eq_some, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.SingletonClosureRuntime.heap_eq_singleton, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.owners_bounds, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.liveHeap_ownership, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.consumed_ownership, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.residual_ownership") (autoDeps := false)
Every residual heap satisfies the singleton description, including after the last owner is consumed.
:::

:::proof "closure-origin-ownership"
Use the count bounds in the invariant before transfer. Afterwards, subtract one from the positive final count and compare the liveness bit with positivity. The dead cell stays in the heap.
:::

:::theorem "closure-origin-saved" (parent := "execution") (uses := "closure-origin-residual") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.residual_env_heapRef_zero, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.residual_env_lookup_heapRef_zero, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.residual_frame_eq_saved, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.residual_savedEnv_heapRef_zero, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.residual_savedEnv_lookup_heapRef_zero, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.residual_return_lookup, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.residual_yielded_value, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.residual_saved_bind_return_lookup") (autoDeps := false)
Heap references in the active and saved environments can only point to zero. A return reads the selected immediate, even when the caller still holds a reference to the closure.
:::

:::proof "closure-origin-saved"
Inspect each environment and the only possible frame. The suspended return reads its fresh destination once the callee result is bound.
:::

:::theorem "closure-origin-dead" (parent := "execution") (uses := "closure-origin-residual") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.residual_dead_cell_post_consumption, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.residual_dead_cell_return_safety") (autoDeps := false)
If the cell is dead then the schedule left one owner and transfer has occurred. Every remaining return and yield uses the selected immediate.
:::

:::proof "closure-origin-dead" (uses := "closure-origin-saved")
Exclude the counting and pending states by liveness. In each remaining state use the return lookup or the yielded value. This argument allows a stale binding that execution never reads.
:::

:::theorem "closure-origin-origins" (parent := "execution") (uses := "closure-origin-residual, closure-origin-state") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.residual_origin_of_contains, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.residual_origin, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.residual_origin_project") (autoDeps := false)
Each residual state satisfies the origin invariant for every name list containing the projection, including the unfiltered and singleton choices.
:::

:::proof "closure-origin-origins"
The remaining code and saved frame contain no creation sites. The sole possible live closure names the projection and carries one of its two arguments.
:::

:::theorem "closure-origin-world" (parent := "execution") (uses := "closure-origin-trial, closure-origin-expected") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.initialExecutionState, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.initialArguments, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.initialWorld") (autoDeps := false)
For encodable inputs, the initial store for the specified symbolic module and its empty witness supply the allocation budget for one capture. Both physical arguments correspond to their semantic inputs, and binding the parameters recovers the operands in order.
:::

:::proof "closure-origin-world"
Use the empty runtime and the object layout to establish the reserve. Encode each payload by doubling it and adding one. Reverse the operand stack for parameter binding. This establishes initial data independently of whether that module was compiled for the schedule.
:::

:::theorem "closure-origin-cover" (parent := "execution") (uses := "closure-origin-trial, closure-origin-sites") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.supported, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.coverage_iff") (autoDeps := false)
The pair program satisfies the Wasm support predicate. A name filter covers its creation sites exactly when it contains the projection.
:::

:::proof "closure-origin-cover" (uses := "closure-origin-validatepair, closure-origin-flow")
The closure flow check accepts exact saturation across the count schedule. The caller opens with the sole partial application. The remaining operations and the projection introduce none.
:::

:::theorem "closure-origin-locals" (parent := "execution") (uses := "closure-origin-trial, closure-origin-expected") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.lowered_functions, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.supported_rows") (autoDeps := false)
Successful supported lowering yields exactly the projection and caller rows. Every supported function has the general object result kind and one of the corresponding declaration, code and local layouts.
:::

:::proof "closure-origin-locals" (uses := "closure-origin-functions, closure-origin-validatepair, closure-origin-results")
Evaluate both lowering results and inspect membership in the function and declaration arrays. The names exclude either mismatched pairing.
:::

:::theorem "closure-origin-context" (parent := "execution") (uses := "closure-origin-trial, closure-origin-expected") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.cachedDeclarationNames_source, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.localKinds_ne_projectRow, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.context_eq_callerContext_with_joins, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.context_eq_callerContext") (autoDeps := false)
At the aligned variable call the projection layout is impossible. The caller layout, program, cache and unrestricted candidate table fix the caller context up to its joins.
:::

:::proof "closure-origin-context"
The call destination requires a local absent from the projection. No nullary calls occur. Compare the context fields, leaving the join list explicit until it is known empty.
:::

:::definition "closure-origin-callrow" (parent := "execution") (uses := "closure-origin-trial, closure-origin-classify, closure-origin-results") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.callSite, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.callResolution") (autoDeps := false)
The call reads the closure from the caller and supplies the second object argument. Its resolution takes the captured first argument from location zero and binds both values to the projection parameters.
:::

:::theorem "closure-origin-resolvepair" (parent := "execution") (uses := "closure-origin-trial") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.callReady, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.resolution_target") (autoDeps := false)
The unfiltered call resolves. In any context for the same program, every resolution of this call on this heap selects the projection.
:::

:::proof "closure-origin-resolvepair" (uses := "closure-origin-callrow")
The explicit site and resolution witness existence. Conversely, lookup forces location zero and the unique cell fixes the function name. Declaration lookup then fixes the target.
:::

:::definition "closure-origin-filter" (parent := "execution") (uses := "closure-origin-trial") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.selectedContext") (autoDeps := false)
Restrict the closure candidate table to source declarations whose names occur in the selected array. Keep their source order and the full program for declaration lookup.
:::

:::theorem "closure-origin-selection" (parent := "execution") (uses := "closure-origin-trial, closure-origin-filter, closure-origin-sites") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.resolution_iff, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.selected_resolution") (autoDeps := false)
For the caller layout, resolution is equivalent to the candidate table containing only source declarations and including the projection. For a table obtained by filtering, this reduces to coverage of the creation sites.
:::

:::proof "closure-origin-selection" (uses := "closure-origin-resolvepair, closure-origin-cover")
Site provenance gives the first condition and the forced target gives the second. Conversely, reuse the unfiltered site and resolution with these membership facts. Filtering preserves provenance.
:::

:::theorem "closure-origin-retention" (parent := "execution") (uses := "closure-origin-trial") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.take_singleton, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.liveHeap_capture_bound, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.take_retainCapacity, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.resolution_take, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.resolution_capture_bound, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.resolution_retainCapacity, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.let_finiteRuntimeSafe, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.apply_finiteRuntimeSafe") (autoDeps := false)
Every saturated resolution on the live singleton heap can take the closure and retain its capture within the header bound. This gives finite runtime safety for a let on that heap.
:::

:::proof "closure-origin-retention" (uses := "closure-origin-capacity, closure-origin-uniform-room")
The sole possible capture is immediate. Its multiplicity at each heap location is zero. Use the bound on the final count and the retain-capacity lemma after decrementing the owner.
:::

:::definition "shared-box-cells" (parent := "contracts") (uses := "source-runtime-model") (lean := "FirBlueprint.Targets.SharedBox.cells") (autoDeps := false)
A second example makes the retain observable. A closure at location
one captures a boxed unsigned 64-bit value at location zero. We track
the two reference counts separately.
:::

:::theorem "shared-box-apply" (parent := "execution") (uses := "shared-box-cells, concrete-heap-relation") (tags := "program-instance, retain-control") (lean := "FirBlueprint.Targets.SharedBox.take, FirBlueprint.Targets.SharedBox.applyShared") (autoDeps := false)
For any payload, allocate the box and closure from the empty heap and
give the closure a second owner. Taking the closure for application
reduces its count from two to one and raises the box count from one
to two. The concrete application carries the related capture and the
take leaves the heap cursor unchanged.
:::

:::proof "shared-box-apply" (uses := "unified-reuse-closure-allocation-budget, closure-origin-capacity")
Reserve the two allocations and extend the witness at each step.
The capture row contains exactly one reference to the box. Apply the
general bound after the parent decrement, then refine the shared take.
This covers the ownership transfer up to dispatch.
:::

:::definition "shared-box-continuation" (parent := "contracts") (uses := "shared-box-cells") (lean := "FirBlueprint.Targets.SharedBox.Continuation.releasedCells, FirBlueprint.Targets.SharedBox.Continuation.program, FirBlueprint.Targets.SharedBox.Continuation.continuation, FirBlueprint.Targets.SharedBox.Continuation.afterRelease") (autoDeps := false)
Extend the shared boxed capture to a two-declaration program whose entry
boxes a 64-bit payload, captures the heap box in `project`, shares the
closure, and invokes it under a saved `.bind` continuation. After `project`
returns the captured box, the continuation releases the remaining closure
reference (`dec c 1`), producing `releasedCells` with location one dead and
location zero live at count one, and then unboxes the returned box.
:::

:::theorem "closure-origin-boxread" (parent := "execution") (uses := "concrete-runtime-relation") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.liveBoxRead") (autoDeps := false)
A live source box and its mapped address determine the physical
payload, descriptor and header. The source supplies the reference
count and persistence flag.
:::

:::proof "closure-origin-boxread"
Use the live heap relation at the mapped address. The source
constructor selects the boxed case. Its semantic scalar fixes the
payload and its header gives the count and flag.
:::

:::theorem "shared-box-continuation-run" (parent := "execution") (uses := "shared-box-continuation, shared-box-apply, named-entry-dead, named-entry-pairdead") (tags := "program-instance, retain-control") (lean := "FirBlueprint.Targets.SharedBox.Continuation.source_release, FirBlueprint.Targets.SharedBox.Continuation.source_unbox_after_release, FirBlueprint.Targets.SharedBox.Continuation.source_steps_with, FirBlueprint.Targets.SharedBox.Continuation.source_steps, FirBlueprint.Targets.SharedBox.Continuation.afterRelease_dead_local_vs_live_read, FirBlueprint.Targets.SharedBox.Continuation.continuation_refines") (autoDeps := false)
For any 64-bit payload and second argument, source execution completes in
eleven steps through the saved `.bind` continuation and returns the payload
with `releasedCells`. Concretely from the empty heap, live closure matching
succeeds both before take (`owners = 2`) and immediately after take
(`owners = 1`), projecting the taken application recovers the non-sentinel
heap box address, and concrete `decrementReference` yields a heap refining
`releasedCells` with unchanged cursor. After release, the returned box
remains live (`rc = 1`) and readable via `readBoxedScalar`, whereas the
saved local `c` remains mapped and physically representable at `.object` and
`.tobject` yet carries `DeadCellRel` and causes `readLiveHeader`,
`closureMatches`, `closureMatchesStep`, `decrementReference`, and
`readBoxedScalar` to fail with `.deadObject`. In particular, blanket
saved-local liveness fails on this cleanly terminating continuation.
:::

:::proof "shared-box-continuation-run" (uses := "shared-box-apply, named-entry-dead, named-entry-pairdead, closure-origin-boxread")
Compose `SharedBox.applyShared` with `ClosureApplicationRel.project_of_refines`,
`LiveHeapRel.closureMatches_refines`,
`LiveHeapRel.decrementReference_refines_with_capacity`, and
`LiveHeapRel.readBoxedScalar_heap_refines` on the surviving box. Apply
`liveHeapRel_dead_heap_still_mapped_and_representable`,
`deadHeader_closureMatchesStep_trap`, `LiveHeapRel.decrementReference_deadObject`,
and `LiveHeapRel.readBoxedScalar_deadObject` to the released closure cell.
:::

:::theorem "shared-box-controls" (parent := "execution") (uses := "shared-box-continuation-run, core-fragment-preservation-refuted, named-entry-dead") (tags := "program-instance, retain-control") (lean := "FirBlueprint.Targets.SharedBox.Continuation.erased_and_dead_controls, FirBlueprint.Targets.SharedBox.Continuation.live_matcher_boundary") (autoDeps := false)
Combining the shared-box continuation with the existing controls rules out
blanket readiness from static admission or value representation alone:
projecting an `.erased` constructor field fails `.tobject` return refinement
despite static core admission; the erased sentinel word `0` is a no-op under
capture retain and checked decrement unlike the heap box capture; physical representability of a saved
local does not imply liveness; and changing `project`'s unused second
parameter to `UInt64` preserves `supportedProgram` and the 11-step source
evaluation while removing the compiled live matcher at capture count one.
:::

:::proof "shared-box-controls" (uses := "shared-box-continuation-run, core-fragment-preservation-refuted, named-entry-dead")
Package `CoreFragment.Counterexample.refutesPreservation`, the sentinel
ownership lemmas `retainClosureCapture_zero` and
`decrementReferenceOnceFuel_sentinel`,
`concreteRuntimeRel_heap_representable_not_implies_live`, and direct
kernel evaluation of `supportedProgram`, `declarationParameterKinds?`, and
`compileClosureCandidateAt` alongside `source_steps_with`.
:::

:::theorem "closure-origin-returns" (parent := "execution") (uses := "closure-origin-trial") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.inside_returnSemanticBinding, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.resumed_returnSemanticBinding, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.inside_returnValueSafe, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.resumed_returnValueSafe, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.inside_sourceAdmissionSafe, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.resumed_sourceAdmissionSafe") (autoDeps := false)
Both the projection return and the resumed caller return satisfy source admission at the general object kind.
:::

:::proof "closure-origin-returns"
Read the selected parameter or the freshly bound destination. Both lookups give a tagged object, which has the required semantic kind.
:::

:::theorem "closure-origin-creation" (parent := "execution") (uses := "closure-origin-trial") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.pap_not_reuseBudgetedDirectSupported, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.capture_not_reuseBudgetedDirectSupported, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.pap_not_sourceAdmissionSafeAt, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.pap_not_codeStepAdmission, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.pap_not_schemaCodeStepAdmission, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.pap_not_schemaSourceAdmissionSafeAt, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.body_not_codeStepAdmission, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.body_not_sourceAdmissionSafeAt") (autoDeps := false)
The current direct, structured step and source admission judgments exclude a let that creates a partial application. The schema variants of the structured judgments also exclude it. In particular, the opening binding of this caller cannot use these rules.
:::

:::proof "closure-origin-creation"
Inspect the let constructors. Direct operations exclude partial application, while the other routes require a different call form. Schema extensions concern field operations. This is a limit of the admission rules and makes no prediction of execution failure.
:::

:::theorem "closure-origin-admit" (parent := "execution") (uses := "closure-origin-residual, closure-origin-filter, closure-origin-sites") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.application_iff, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.residual_admission_iff, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.filtered_admission, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.call_admission_iff") (autoDeps := false)
At the saturated call, source admission is equivalent to resolution. For filtered candidates it is equivalent to coverage. That same coverage suffices at every residual code state.
:::

:::proof "closure-origin-admit" (uses := "closure-origin-returns, closure-origin-selection")
The nonempty variable application cannot use a direct operation, named call, external or lazy cache rule. The other residual code states use ordinary count operations and safe returns.
:::

:::theorem "closure-origin-finite" (parent := "execution") (uses := "closure-origin-residual") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.residual_finite") (autoDeps := false)
Finite runtime safety holds at every residual code state in any compiler context.
:::

:::proof "closure-origin-finite" (uses := "closure-origin-retention, closure-origin-changes")
The suffix balance gives increment headroom for the unique heap cell. Use the retention result at the application. The other nodes impose no further finite runtime conditions.
:::

:::theorem "closure-origin-focus" (parent := "execution") (uses := "closure-origin-residual") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.focus_iff, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.off_call_ready, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.unfiltered_focus") (autoDeps := false)
At an aligned supported focus, admission requires candidate provenance and projection membership only at the application. Every other residual state satisfies the production readiness predicate. The unrestricted table suffices at every aligned residual focus.
:::

:::proof "closure-origin-focus" (uses := "closure-origin-locals, closure-origin-context, closure-origin-admit, closure-origin-selection")
Recover the result kind and the two possible local layouts. At the application eliminate the projection layout by the missing destination local. The candidate criterion then applies without any assumption about joins.
:::

:::theorem "closure-origin-reachablecode" (parent := "execution") (uses := "closure-origin-trial, closure-origin-filter, closure-origin-sites") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.reachable_admission_iff") (autoDeps := false)
For the projection program, a name filter covers every creation site if and only if every code state reached after at least two transitions satisfies source admission and finite runtime safety in the filtered caller context.
:::

:::proof "closure-origin-reachablecode" (uses := "closure-origin-stable, closure-origin-attained, closure-origin-admit, closure-origin-finite")
For sufficiency, apply preservation after allocation and use both residual results. For necessity, run the schedule to its end. At this reached call, admission forces the selected target. The two initial transitions are outside the quantifier.
:::

# A validated entry outside the admission rules
%%%
tag := "closure-funded-entry"
%%%

The previous section identified a missing rule at the opening binding.
That observation alone leaves a possibility that no validated compiler
state ever reaches the binding. Here we construct the entry, supply the
allocation budget and follow the result back to a decoded Wasm value.

:::definition "closure-origin-family" (parent := "execution") (uses := "closure-origin-trial, closure-origin-expected") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.symbolicModule") (autoDeps := false)
For an arbitrary schedule the caller contains the corresponding list of count operations. The two generated functions determine the imported operations, the dispatch table and the closure descriptors.
:::

:::theorem "closure-origin-collector" (parent := "execution") (uses := "closure-origin-family") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.collection_split, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.countCode_collectInstruction_abiWellFormed, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.countCode_collectInstruction_size_le, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.collect_tail") (autoDeps := false)
Immediately before the count operations the compiler has collected exactly the partial application import. The schedule and the dispatch tail preserve ABI well-formedness and add at most one import per operation and eight for dispatch.
:::

:::proof "closure-origin-collector"
Evaluate the projection and the initial capture. An insertion extends the import array by at most one and every count operation has a valid signature. For each of the two dispatch candidates inspect both matcher calls, the partial application and the projection.
:::

:::theorem "closure-origin-members" (parent := "execution") (uses := "closure-origin-family, closure-origin-expected") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.mem_foldl_countCode, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.mem_foldl_dispatch, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.mem_collectRuntimeOps_iff") (autoDeps := false)
The runtime operations are exactly the eight fixed operations and the increments and decrements that actually occur in the schedule. Repeated occurrences need no new import.
:::

:::proof "closure-origin-members"
Maintain agreement between the collector’s set of seen operations and its output. Follow the generated schedule and both dispatch branches. Membership persists through insertion and each encountered call contributes its key.
:::

:::theorem "closure-origin-lowered" (parent := "execution") (uses := "closure-origin-family") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.lowered, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.collected_bounds, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.lowered_schedule") (autoDeps := false)
Every invocation lowers to the specified symbolic module, with at most nine imports plus the schedule length.
:::

:::proof "closure-origin-lowered" (uses := "closure-origin-collector, closure-origin-functions, closure-origin-validatepair")
Compose the three parts of the collector and discharge the ABI check. Evaluate declaration lowering with the empty cache and use the collected array length to bound imports.
:::

:::definition "closure-origin-rootargs" (parent := "execution") (uses := "closure-origin-trial") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.inputs, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.allocation") (autoDeps := false)
The initial Wasm operand stack places the second encoded input on top. Reserve the allocation size of a closure with one general object capture.
:::

:::theorem "closure-origin-reserve" (parent := "execution") (uses := "closure-origin-rootargs") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.cache, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.allocated_budget") (autoDeps := false)
Checked compilation gives a valid empty cache. The initial concrete store and witness support the exact forty-byte reserve and the source closure ABI.
:::

:::proof "closure-origin-reserve" (uses := "closure-origin-context")
The lowerer uses the computed cache names as initializers. There are none. Instantiate the initial runtime relation with the one-capture layout.
:::

:::theorem "closure-origin-generatedrow" (parent := "execution") (uses := "closure-origin-trial, supported-export-package") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.generated_export") (autoDeps := false)
A successful lowering, adaptation and host resolution provide the generated entry row and its supported main export together. They select the same target function and the caller has the general object result kind and no candidate filter.
:::

:::proof "closure-origin-generatedrow" (uses := "closure-origin-canonical, closure-origin-cover, closure-origin-locals")
Obtain the row and export together. The caller and projection have
distinct source names, so the supported row must be the caller.
:::

:::theorem "closure-origin-rootlocals" (parent := "execution") (uses := "closure-origin-trial, closure-origin-rootargs") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.rootSlots, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.rootOperands") (autoDeps := false)
For any generated caller row, the first two locals hold the two encoded inputs in source order. The semantic parameters, physical stack and local bindings agree for every encodable pair.
:::

:::proof "closure-origin-rootlocals" (uses := "closure-origin-classify, closure-origin-pairing")
Use the parameter classification to recover the exact slots. Reverse the operand stack, bind the semantic parameters and read positions zero and one of the target function’s initial locals.
:::

:::theorem "closure-origin-rootframe" (parent := "execution") (uses := "lcnf-entry-condition") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.ownershipFrame, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.rootFrame") (autoDeps := false)
For a generated row with represented arguments and a validated cache, the ordinary initial store supplies the ABI frame at any reserve that fits the address space, using the external implementation that rejects requests.
:::

:::proof "closure-origin-rootframe"
Construct the entry frame from parameter binding and the concrete runtime relation. Empty reuse facts leave no saved capacity obligations. Transport local alignment and cache validity to the adapted function.
:::

:::theorem "closure-origin-root" (parent := "execution") (uses := "closure-origin-trial, closure-origin-rootargs, lcnf-entry-condition") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.generated_entry") (autoDeps := false)
Each checked compilation and encodable input pair gives an actual export entry satisfying the production entry condition with the one-capture reserve.
:::

:::proof "closure-origin-root" (uses := "closure-origin-reserve, closure-origin-generatedrow, closure-origin-rootlocals, closure-origin-rootframe")
Obtain the generated row and supported export together, and transfer the parameter count and concrete frame along their target function equality.
:::

:::theorem "closure-origin-bodyrun" (parent := "execution") (uses := "closure-origin-trial") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.initialBody_steps, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.initialBody_evaluates") (autoDeps := false)
Starting at the entry body, the source evaluation reaches the final
yield in six steps plus the length of the schedule. The observation
records the selected tag and the heap after the call.
:::

:::proof "closure-origin-bodyrun" (uses := "closure-origin-allocate, closure-origin-split, closure-origin-enter, closure-origin-deliver")
Account for allocation, the count prefix and five transitions to the final yield. Inspect the terminal state to read the observation.
:::

:::theorem "closure-origin-onlygap" (parent := "execution") (uses := "closure-origin-trial") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.reached_finiteRuntimeSafe, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.reached_admission_failure_iff") (autoDeps := false)
Every code state reached from entry satisfies finite runtime safety. In the unfiltered caller context, failure of source admission at such a state occurs exactly after one transition.
:::

:::proof "closure-origin-onlygap" (uses := "closure-origin-allocate, closure-origin-stable, closure-origin-creation, closure-origin-admit, closure-origin-finite, closure-origin-resolvepair")
There is no code at the initial invocation. At the body the partial application cannot be a saturated call, so retention is vacuous even though admission fails. After allocation the residual invariant supplies both conclusions.
:::

:::theorem "closure-origin-laws" (parent := "execution") (uses := "closure-origin-trial, closure-origin-residual, source-invariant-laws") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.residual_laws_iff, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.invariant_after_creation_iff, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.entry_obstruction") (autoDeps := false)
After allocation, the existence of a preserved ready invariant is equivalent to readiness at the saturated call. The explicit residual invariant works whenever any invariant does. At named entry an invariant must also cover the opening binding.
:::

:::proof "closure-origin-laws" (uses := "closure-origin-stable, closure-origin-attained, closure-origin-split, closure-origin-focus, closure-origin-allocate")
Every invariant containing the allocated state reaches the call by the count trace. Conversely all other residual states are ready and preservation holds. The named entry reaches the opening binding directly.
:::

:::theorem "closure-origin-reject" (parent := "execution") (uses := "closure-origin-trial, lcnf-entry-condition, admission-interface") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.initialBody_not_sourceReadyAt, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.initialBody_not_schemaSourceReadyAt, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.not_currentStepAdmission") (autoDeps := false)
For any supported export of this body satisfying the entry condition on the two arguments with matching caches, neither ordinary nor schema-indexed readiness holds at the root. Uniform current-step admission fails too.
:::

:::proof "closure-origin-reject" (uses := "closure-origin-creation, closure-origin-allocate")
Instantiate the supported export’s validated root. The actual source transition forces a let admission for partial application, which each of these judgments excludes.
:::

:::theorem "closure-origin-boundary" (parent := "execution") (uses := "closure-origin-trial, source-invariant-laws, admission-interface") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.creation_boundary") (autoDeps := false)
For checked compilation and encodable inputs, the source body returns successfully. Neither the current admission theorem nor a preserved source-ready invariant containing the named start can justify that execution.
:::

:::proof "closure-origin-boundary" (uses := "closure-origin-root, closure-origin-bodyrun, closure-origin-reject, closure-origin-laws")
Use the funded entry to instantiate the readiness obstruction and apply the entry transition. The body trace supplies the independent successful evaluation.
:::

:::theorem "closure-origin-representations" (parent := "execution") (uses := "closure-origin-trial") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.physicalAnswer_cases, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.physicalAnswer_eq_of_not_promoted, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.physicalAnswer_eq_of_promotedTags_nil") (autoDeps := false)
An object word related to the selected tag is either its immediate encoding or an address recorded as a promoted tag. Without a matching promotion the immediate word is forced.
:::

:::proof "closure-origin-representations"
Inspect the tagged-reference alternatives. The immediate case gives the payload bound, and the promoted case supplies the witness lookup.
:::

:::theorem "closure-origin-word" (parent := "execution") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.word32_toNat, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.word32_of_i32_eq") (autoDeps := false)
Encoding a 32-bit word in a Wasm lane preserves its numeric value.
Equal lanes therefore identify the same word. Two different words
can still represent the same source tag.
:::

:::proof "closure-origin-word"
Recover the original word by decoding the unsigned payload of the lane.
Applying this inverse to both sides of an equality gives the result.
:::

:::theorem "closure-origin-decoding" (parent := "execution") (uses := "closure-origin-trial, return-post") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.refinedReturnPost_answer, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.refinedReturnPost_immediate_of_no_promoted_header, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.refinedReturnPost_immediate_of_odd, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.refinedReturnPost_promoted_witness") (autoDeps := false)
The public postcondition clears the failure channel and returns a word that decodes to the selected tag. An odd word or the absence of live promoted tag headers forces immediate encoding. A successful allocation of a promoted tag can also realize the postcondition.
:::

:::proof "closure-origin-decoding" (uses := "closure-origin-representations, closure-origin-word")
Follow the value relation into the concrete heap. A promoted tag has a live header and an even address. Extending the witness at a fresh promoted allocation preserves the semantic runtime. This last construction concerns the relation alone.
:::

:::theorem "closure-origin-decoded" (parent := "execution") (uses := "closure-origin-trial, closure-origin-rootargs, return-post") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.decoded_result") (autoDeps := false)
Given checked compilation, encodable inputs and room for nine imports
plus the number of count operations in the index space, the export meets
the public return condition. Its word above the caller's stack suffix
decodes in the final heap to the chosen input.
:::

:::proof "closure-origin-decoded" (uses := "closure-origin-concrete, closure-origin-lowered, closure-origin-decoding")
Identify the lowered module to bound the number of imports. Apply the
schedule theorem and decode the result using the public postcondition.
:::

:::theorem "closure-origin-funded" (parent := "execution") (uses := "closure-origin-example, lcnf-entry-condition, admission-interface, return-post") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.projection_boundary") (autoDeps := false)
For each projection the compiler produces one module serving all encodable pairs. On the same forty-byte entry, the source returns and the exported Wasm result decodes to the selected input even though the current general admission and hereditary readiness requirements fail.
:::

:::proof "closure-origin-funded" (uses := "closure-origin-accepted, closure-origin-root, closure-origin-boundary, closure-origin-decoded")
Use the checked increment and decrement schedule with a single owner at transfer. Assemble the entry, the counterexample to admission and the decoded export result for the very same compilation, arguments and store.
:::

# Resuming validation after closure allocation
%%%
tag := "closure-capture-path"
%%%

:::theorem "closure-origin-represented" (parent := "execution") (uses := "concrete-heap-relation") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.representedClosure") (autoDeps := false)
A live closure in a represented heap has a mapped address, an
allocation descriptor and a decoder for every capture. The descriptor
records the same target, arity and number of captures as the source.
:::

:::proof "closure-origin-represented"
The source lookup gives a concrete cell. Liveness rules out a released
cell and the object shape selects the closure case. Read its decoder
at the same target and row.
:::

:::theorem "closure-origin-capture-addresses" (parent := "execution") (uses := "concrete-heap-relation") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.closureCapturesBeforeNext") (autoDeps := false)
Every heap address captured by a live represented closure precedes
the allocation cursor. The referenced cell itself may be dead.
:::

:::proof "closure-origin-capture-addresses" (uses := "closure-origin-represented")
Pick an occurrence and decode its slot at the recorded kind. Both
object kinds that can represent a heap address give a location mapping.
The heap relation supplies a source cell below the cursor.
:::

:::theorem "closure-origin-descriptor" (parent := "execution") (uses := "closure-origin-trial") (tags := "program-instance, retain-control") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.liveHeap_closureDescriptor, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.liveHeap_not_closureAllocationsPersistent") (autoDeps := false)
In the projection example, the live closure at source address zero
has one capture. Its descriptor rules out persistence from the empty
allocation map at every reference count.
:::

:::proof "closure-origin-descriptor" (uses := "closure-origin-represented")
Specialize the decoder to the singleton heap. Persistence would put
its descriptor in the initial map, where the lookup fails.
:::

:::theorem "closure-origin-initialgap" (parent := "execution") (uses := "closure-origin-trial") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.validatedCodeOutcome_heapRel_and_closureAllocationsPersistent, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.counted_no_initial_outcome") (autoDeps := false)
No validated code outcome indexed by the initial witness describes the caller during the reference count prefix. This holds for every remaining schedule and target state.
:::

:::proof "closure-origin-initialgap" (uses := "closure-origin-descriptor")
Extract heap relatedness and backwards persistence from the outcome. The descriptor at address zero contradicts their conjunction.
:::

:::definition "closure-origin-callerrest" (parent := "execution") (uses := "closure-origin-trial") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.suffix") (autoDeps := false)
After storing the closure the caller runs the reference count prefix, applies the closure to the second argument and returns the result.
:::

:::theorem "closure-origin-capturelet" (parent := "execution") (uses := "closure-origin-trial, closure-origin-expected") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.callerEnv_eq_bind_capture, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.capture_semanticClosureResult, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.capture_sourceLetResult, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.capture_letStepSimulates") (autoDeps := false)
At the capture, a simulation of the call supplies the ordinary let simulation with the same target locals. The source binds the freshly allocated closure at address zero.
:::

:::proof "closure-origin-capturelet"
Evaluate the singleton argument and identify the semantic allocation and binding. Combine the source let result with the target steps of the call simulation.
:::

:::theorem "closure-origin-allocfacts" (parent := "execution") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.allocateClosure_guards, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.allocateClosure_extent") (autoDeps := false)
A successful closure allocation resolves both table IDs. The descriptor
has the right length, the captures form a proper prefix and the arity
fits in a header word. The word at the aligned input cursor classifies as a heap pointer.
The new cursor follows the entire layout within the address space.
:::

:::proof "closure-origin-allocfacts"
Invert the length checks, table searches and checked arity conversion.
Use these facts to decompose the allocation into the header allocation
and field writes. The latter preserve the cursor. The layout already
includes the header and padding.
:::

:::theorem "closure-origin-applystep" (parent := "execution") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.partialApplyStep_return_iff, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.partialApplyStep_return_word") (autoDeps := false)
The partial application host step returns exactly when the argument
count agrees, the lanes decode, and closure allocation succeeds with
the returned address and heap. The resulting store replaces the heap
and clears the failure channel. A returned address word identifies the
exact allocation even without a frontier invariant.
:::

:::proof "closure-origin-applystep" (uses := "closure-origin-word")
Split on the length test, decoding and allocation. Each failure traps.
The word recovered from a successful result equals the allocation
address by the round trip through its 32-bit encoding.
:::

:::theorem "closure-origin-cursor" (parent := "execution") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.partialApplyFn_return_replaceHeap, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.partialApplyFn_return_store_and_cursor") (autoDeps := false)
A successful partial application replaces the heap while preserving globals and external state. At a valid allocation frontier it returns the old cursor and advances by the closure layout size.
:::

:::proof "closure-origin-cursor" (uses := "closure-origin-applystep, closure-origin-allocfacts")
Follow the successful decoding, allocation and capture writes. The object starts at the old frontier and the aligned layout already includes its header.
:::

:::theorem "closure-origin-captureslot" (parent := "execution") (uses := "closure-origin-trial, closure-origin-expected") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.entryRow_binding_slots, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.set_capture_slot_eq, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.set_capture_slot, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.adapted_entryRow_shape, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.entry_toLocals_set_capture") (autoDeps := false)
The generated caller has two parameters and two locals. Installing a word at index two preserves the parameters, the operand stack and the other local.
:::

:::proof "closure-origin-captureslot"
Compute the binding positions and adapted local layout. Index two selects the first nonparameter slot. Inspect the other three reads after the update.
:::

:::theorem "closure-origin-captureflat" (parent := "execution") (uses := "closure-origin-expected") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.capture_flat") (autoDeps := false)
The adapted operand load and partial application form a two-instruction sequence. Appending a local store gives a flat structured program.
:::

:::proof "closure-origin-captureflat"
Adapt each instruction separately and use the runtime import classification for the call.
:::

:::theorem "closure-origin-capturecode" (parent := "execution") (uses := "closure-origin-trial, closure-origin-expected") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.capture_compileLetValue, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.capture_result_local, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.capture_compileArgs, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.capture_evalArgs, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.capture_regular, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.capture_refines") (autoDeps := false)
The capture reads the first parameter as an object, calls the partial application import and leaves an object for the closure binding. The operand agrees with the projection signature.
:::

:::proof "closure-origin-capturecode" (uses := "closure-origin-local-argument")
Compute the local and argument lookups and the checked kinds of the two projection parameters. The captured singleton is a regular prefix.
:::

:::theorem "closure-origin-suffixvalid" (parent := "execution") (uses := "closure-origin-callerrest") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.capture_continuation_aligned, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.rcSuffix_aligned") (autoDeps := false)
Validation of the whole body gives aligned validation of the continuation after capture and after every prefix of count operations.
:::

:::proof "closure-origin-suffixvalid"
Invert the leading let. Induct on the removed count operations, preserving the validation context in each branch.
:::

:::theorem "closure-origin-freshframe" (parent := "execution") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.rejectExternalsOwnershipFrame, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.rejectExternalsCacheAbiFrame, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.ownershipFrame_withValues, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.cacheAbiFrame_withValues") (autoDeps := false)
For rejected externals and empty reuse facts, the state relation, local layout, table agreement, space, cache and closure ABI facts suffice for a cache frame. Changing the operand stack preserves such a frame.
:::

:::proof "closure-origin-freshframe"
The external cases cannot succeed. Construct the ownership and cache fields, then observe that binding reads depend only on parameters and locals.
:::

:::theorem "closure-origin-emptycache" (parent := "execution") (uses := "closure-origin-trial") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.lazyCacheGlobalsRel_of_empty, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.liveHeap_cacheGlobalsRel, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.consumed_cacheGlobalsRel") (autoDeps := false)
The live and consumed projection heaps have no cached globals. A store with the original host globals satisfies the cache relation for either heap.
:::

:::proof "closure-origin-emptycache"
Use the empty initializer table and source globals to discharge the cache obligations. The initial static layout is preserved.
:::

:::theorem "closure-origin-restart" (parent := "execution") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.validatedCodeRestart") (autoDeps := false)
A validated focus with empty caller stacks and a cache frame can start a validated code outcome indexed by its current heap, store and witness.
:::

:::proof "closure-origin-restart"
Use the empty continuation relation and reflexive persistence at the new point of entry. This makes no assertion about allocations before that point.
:::

:::theorem "closure-origin-capturetape" (parent := "execution") (uses := "closure-origin-family") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.collectRuntimeOps_head, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.callIndex_capture_symbolicModule, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.callIndex_capture, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.capture_tape") (autoDeps := false)
The capture always adapts to a load of local zero and a call to import zero. Both indices are independent of the later count operations.
:::

:::proof "closure-origin-capturetape" (uses := "closure-origin-lowered")
The first runtime operation survives every later insertion. Its position determines the import index in the lowered module. Compute the adapted pair.
:::

:::theorem "closure-origin-installed" (parent := "execution") (uses := "closure-origin-callerrest, closure-origin-rootargs, lcnf-entry-condition") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.installed") (autoDeps := false)
The address returned by the host is the word written into caller slot two and recorded for source address zero. The resulting execution state needs no remaining allocation reserve.
:::

:::proof "closure-origin-installed" (uses := "closure-origin-capturecode, unified-reuse-closure-pap-operands-regular, unified-reuse-closure-pap-allocation, unified-reuse-closure-pap-initial")
Instantiate the allocation theorem with the generated local layout and evaluated operand. Identify the result index and retain the host return, local update and descriptor binding together.
:::

:::definition "closure-origin-checkpoint" (parent := "execution") (uses := "closure-origin-callerrest, closure-origin-rootargs") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.Captured") (autoDeps := false)
A capture checkpoint records a three-step structured execution from function entry, the word in slot two and the new heap cursor. The residual validation starts at the allocated heap with a changed witness.
:::

:::theorem "closure-origin-capturepath" (parent := "execution") (uses := "closure-origin-checkpoint, lcnf-entry-condition") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.capture_path") (autoDeps := false)
From the funded export entry and an import table fitting the index space, three Wasm instructions reach the checkpoint. Local two contains the heap base and the cursor has advanced forty bytes.
:::

:::proof "closure-origin-capturepath" (uses := "closure-origin-installed, closure-origin-captureslot, closure-origin-cursor, closure-origin-emptycache, closure-origin-freshframe, closure-origin-captureflat, closure-origin-capturelet, closure-origin-capturetape, closure-origin-allocate, closure-origin-suffixvalid, closure-origin-restart, closure-origin-initialgap")
Split the adapted body at the first let and simulate the load, call and store. Identify the source successor by determinism. Rebuild the cache frame and resume validation there. The initial witness is impossible by descriptor persistence.
:::

:::theorem "closure-origin-checkedcapture" (parent := "execution") (uses := "closure-origin-checkpoint, closure-origin-example") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.checked_capture, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.projection_capture") (autoDeps := false)
Checked compilation and a schedule length plus nine within the index space give this checkpoint for all encodable pairs. Both projections with the increment and decrement schedule meet these hypotheses.
:::

:::proof "closure-origin-checkedcapture" (uses := "closure-origin-root, closure-origin-lowered, closure-origin-capturepath, closure-origin-accepted")
Take the generated export and its entry frame, bound the import count by lowering, then specialize to the two checked compilations.
:::

# From a live closure to the exported result
%%%
tag := "closure-counted-return"
%%%

:::theorem "closure-origin-countsupport" (parent := "execution") (uses := "closure-origin-trial, closure-origin-expected") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.inc_supported, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.executeStep_counted_inc, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.dec_supported, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.executeStep_counted_dec") (autoDeps := false)
A nonoverflowing increment and a decrement strictly below the current count satisfy the compiler’s ordinary effect predicates at the caller. Their source steps change only the count and the remaining code.
:::

:::proof "closure-origin-countsupport" (uses := "closure-origin-capturecode, closure-origin-changes")
Recover the object local and look up the captured closure. The singleton heap makes the header bound the arithmetic bound on the new count. Evaluate the matching source instruction.
:::

:::theorem "closure-live-header" (parent := "execution") (uses := "concrete-heap-relation") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.liveClosureHeader_of_liveHeapRel") (autoDeps := false)
For every live closure, the related heap exposes the mapped address
and live header, including the exact reference count, persistence
flag and number of captures. Its descriptor agrees with the witness.
:::

:::proof "closure-live-header"
Look up the source cell in the heap relation. Only the closure case
can describe this object. Read the header and both descriptor lookups
at the address supplied by that case.
:::

:::theorem "closure-origin-liveheader" (parent := "execution") (uses := "closure-origin-trial") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.liveHeap_header") (autoDeps := false)
In the pair example the closure at location zero has the specified
reference count and one capture. Its header and descriptor agree.
:::

:::proof "closure-origin-liveheader" (uses := "closure-live-header")
Specialize the general header result to the closure at location zero
and the single captured argument.
:::

:::theorem "closure-origin-slotaddress" (parent := "execution") (uses := "closure-origin-trial, closure-origin-expected") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.slot_address, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.slot_address_value_eq_heapBase, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.slot_address_at_heapBase") (autoDeps := false)
When caller slot two contains the heap base, the address assigned to source location zero has exactly that value and is classified as a heap pointer.
:::

:::proof "closure-origin-slotaddress"
Read the environment relation at the closure binding. Its physical object representation fixes the word. Both address values fit the word size, so equality of their encodings gives equality of the addresses.
:::

:::theorem "closure-origin-countindices" (parent := "execution") (uses := "closure-origin-expected") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.countCode_adapt_nil, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.countCode_adapt_cons, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.countCode_adapt_length, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.countCode_adapt_getElem?, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.countCode_adapt_getElem, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.countCode_adapt") (autoDeps := false)
The adapted reference count sequence has twice as many instructions as operations. Operation number i reads local two and calls the import selected for its direction and amount.
:::

:::proof "closure-origin-countindices"
Split the head pair and recurse on the tail. Index the two instructions at twice the operation number and its successor.
:::

:::theorem "closure-origin-pairindices" (parent := "execution") (uses := "closure-origin-family") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.callIndex_project_symbolicModule, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.callIndex_main_symbolicModule, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.callIndex_project, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.callIndex_main, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.instruction_call_project, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.instruction_call_main, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.adapted_internal_functions, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.call_project_selects_internal, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.call_main_selects_internal, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.adapt_projectRow, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.adapted_exports") (autoDeps := false)
The internal calls of the lowered module select the projection and caller immediately after the imports, in that order. The adapted source map and exports identify the same functions.
:::

:::proof "closure-origin-pairindices" (uses := "closure-origin-lowered")
Rule out declaration imports, then compute the two function searches. Transport the resulting indices through adaptation and compute the body of the projection.
:::

:::theorem "closure-origin-countlayout" (parent := "execution") (uses := "closure-origin-trial, closure-origin-expected") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.entryRow_functionTerminal_nil, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.entryRow_body_adapted, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.capture_store_adapted, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.return_tail_adapted, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.entryRow_body_count_split, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.entryRow_body_count_split_exact") (autoDeps := false)
Every split of the count schedule splits the generated body into the three capture instructions, both adapted count sequences, the dispatcher and a store to local three followed by a load and return.
:::

:::proof "closure-origin-countlayout" (uses := "closure-origin-pairindices, closure-origin-capturecode, closure-origin-capturetape")
The capture alone is longer than the projection, so the supported caller selects the other internal function. Split its adaptation at each concatenation and compute the two fixed ends.
:::

:::theorem "closure-inc-inversion" (parent := "execution") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.compileCode_inc_invert, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.compileCode_dec_invert") (autoDeps := false)
Successful compilation of an increment or decrement also compiles
its continuation. A persistent operation leaves exactly that continuation.
Otherwise the compiler reads the named local and calls the corresponding
helper, preserving the amount, check flag and any object field count.
:::

:::proof "closure-inc-inversion"
Inspect compilation of the tail. If it failed, the whole instruction
would have failed. Only the ordinary case needs a successful local lookup.
:::

:::theorem "closure-origin-countinversion" (parent := "execution") (uses := "closure-origin-expected") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.compileCode_rcPrefix_eq, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.codeAdapted_rcPrefix_split, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.codeAdaptedWithSuffix_rcPrefix_split") (autoDeps := false)
Adaptation of a count prefix followed by arbitrary code factors into the adapted counts and the adapted continuation. An existing suffix remains attached to the continuation.
:::

:::proof "closure-origin-countinversion" (uses := "closure-inc-inversion")
Invert compilation of either count operation. Induct on the prefix, split the adapter over concatenation and reattach any trailing instructions.
:::

:::theorem "closure-origin-pairfields" (parent := "execution") (uses := "closure-origin-trial") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.resolution_captures, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.resolution_targetResultKind, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.resolution_calleeEnv, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.resolution_fields") (autoDeps := false)
Every resolution at the pair call uses the closure at source location zero. It binds the captured and supplied values in order, selects the projection body and returns the object kind.
:::

:::proof "closure-origin-pairfields" (uses := "closure-origin-resolvepair, closure-origin-classify, closure-origin-results")
Invert the two lookups and inspect the closure cell. Identify the selected declaration, then evaluate its parameter kinds, result, binding and body.
:::

:::theorem "closure-origin-projectcode" (parent := "execution") (uses := "closure-origin-trial, closure-origin-expected") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.callee_row") (autoDeps := false)
The generated callee row for the projection returns the chosen parameter. Its Wasm code loads local zero or one and returns.
:::

:::proof "closure-origin-projectcode" (uses := "closure-origin-locals, closure-origin-pairindices")
Use the two possible lowered rows and the declaration name to identify the projection. Compute its adaptation and read the declaration body.
:::

:::theorem "closure-origin-countglobals" (parent := "execution") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.incCall_preserves_globals_externals_cursor, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.decCall_preserves_globals_externals_cursor, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.countRuntimeHost_preserves_globals_externals_cursor, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.resolvedCountCall_preserves_globals_externals_cursor, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.callIndexCountCall_preserves_globals_externals_cursor") (autoDeps := false)
Successful checked count operations preserve the allocation cursor, host and Wasm globals and installed externals. This holds even for the recursive decrement path, including a call resolved by its import index.
:::

:::proof "closure-origin-countglobals"
Track the cursor through each header write and the fold over released children. Inspect the successful runtime calls and the mapping from the selected import to the resolved host function.
:::

:::theorem "closure-origin-pair-application" (parent := "execution") (uses := "closure-origin-example") (tags := "program-instance, retire-after-return") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.compileLetValue_applyPair_eq_compileClosureDispatch") (autoDeps := false)
In any compiler context with a slot for the closure and a tagged
object slot for the argument, the pair application compiles to
the generated dispatcher on a single read of the argument.
:::

:::proof "closure-origin-pair-application" (uses := "closure-origin-local-argument")
Use the two slot lookups and the singleton argument equation in the
compiler rule for a variable call. This leaves the candidate selection
open for both the filtered and the full table.
:::

:::theorem "closure-origin-callertape" (parent := "execution") (uses := "closure-origin-trial, closure-origin-expected") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.compileLetValue_applyPair_eq_dispatch, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.caller_tail_tape_of_unfiltered") (autoDeps := false)
With unfiltered candidates, the adapted tail at the saturated call starts with the generated dispatcher. It then stores and reads slot three and returns, before any extra suffix.
:::

:::proof "closure-origin-callertape" (uses := "closure-origin-pair-application, closure-origin-capturecode, closure-origin-branches, closure-origin-classify, closure-origin-results")
Compile the supplied operand and identify the candidate chain. Invert adaptation of the binding and return, and compute their common local index.
:::

:::definition "closure-origin-atcode" (parent := "execution") (uses := "closure-origin-trial") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.AtCode") (autoDeps := false)
A validated code state records the active function and witness. Both the active result and the result selected by the outer export have object kind. The latter is read from the checked stack of saved callers.
:::

:::theorem "closure-origin-callpath" (parent := "execution") (uses := "closure-origin-atcode, closure-origin-trial, closure-origin-expected") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.enter_projection") (autoDeps := false)
At the end of the count schedule a saturated application enters the selected projection with its two-instruction body. It retains the current witness and the original export result kind.
:::

:::proof "closure-origin-callpath" (uses := "closure-origin-selection, closure-origin-resolvepair, closure-origin-retention, closure-origin-enter, closure-origin-projectcode, closure-origin-pairfields")
Resolve the unfiltered call and prove room for retaining the captured value. Stage the source push with no target steps, then enter the generated callee using the validated caller stack.
:::

:::theorem "closure-origin-bindpath" (parent := "execution") (uses := "closure-origin-atcode") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.resume_projection") (autoDeps := false)
The callee return takes two structured steps. A positive number of further steps restores the caller with the same witness and the original result kind.
:::

:::proof "closure-origin-bindpath" (uses := "closure-origin-returns, closure-origin-deliver")
Admit the selected return from the parameter binding, use the checked return rule and discharge the saved bind. The empty source stack now identifies the original result kind.
:::

:::theorem "closure-origin-finishpath" (parent := "execution") (uses := "closure-origin-atcode, closure-origin-rootargs, return-post") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.finish_projection") (autoDeps := false)
A structured path from the generated entry to the resumed caller suffices for termination of the exported function with the refined return postcondition, given the entry arity.
:::

:::proof "closure-origin-finishpath" (uses := "closure-origin-returns, closure-origin-deliver")
Use the result binding to validate the last return. Pass the resulting yield and supported stack to the terminal bridge, which unwinds any remaining labels.
:::

:::definition "closure-origin-counting" (parent := "execution") (uses := "closure-origin-trial, closure-origin-callerrest") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.Counting") (autoDeps := false)
During the count prefix, validation relates the current heap and code to the store and witness at the capture checkpoint. The current count and unexecuted suffix index the relation.
:::

:::theorem "closure-origin-countpath" (parent := "execution") (uses := "closure-origin-counting") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.Counting.advance") (autoDeps := false)
Any prefix accepted by the balance test takes exactly two structured steps per operation. It leaves the witness, caller locals and target frames unchanged.
:::

:::proof "closure-origin-countpath" (uses := "closure-origin-countsupport")
Induct on the prefix. Each successful test supplies the support needed by the validated increment or decrement rule. Add its two steps to the remaining path.
:::

:::theorem "closure-origin-remaining" (parent := "execution") (uses := "closure-origin-counting, closure-origin-expected") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.Counting.remaining_code") (autoDeps := false)
At every cut in the unfiltered schedule the current Wasm code starts with twice as many instructions as there are remaining count operations, followed by dispatch and the caller return sequence.
:::

:::proof "closure-origin-remaining" (uses := "closure-origin-countinversion, closure-origin-capturecode, closure-origin-callertape, closure-origin-countindices")
Invert the remaining count prefix and the application. Read the resulting tape from the structured focus.
:::

:::theorem "closure-origin-headerpath" (parent := "execution") (uses := "closure-origin-checkpoint, closure-origin-counting") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.Counting.read_header, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.Captured.prefix_path") (autoDeps := false)
After the initial three instructions and two more per executed operation, the live header at the heap base contains exactly the count computed by the source balance test. This holds at every split of the schedule.
:::

:::proof "closure-origin-headerpath" (uses := "closure-origin-slotaddress, closure-origin-liveheader, closure-origin-split, closure-origin-countpath")
Follow the source and validated target to the same split. The unchanged local pins the witness address to the heap base. Read the count through the current heap relation.
:::

:::theorem "closure-origin-countreturn" (parent := "execution") (uses := "closure-origin-checkpoint, return-post") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.Captured.export, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.checked_count_path") (autoDeps := false)
The checkpoint suffices for a validated execution through saturation and both returns, with the generated unfiltered caller and object result. Checked compilation supplies the checkpoint under the schedule size and input bounds.
:::

:::proof "closure-origin-countreturn" (uses := "closure-origin-headerpath, closure-origin-callpath, closure-origin-bindpath, closure-origin-finishpath, closure-origin-countlayout, closure-origin-captureslot, closure-origin-checkedcapture")
Use the last cut, enter the selected callee and resume the caller. The adapted caller has exactly two parameters. Apply the terminal bridge to the composed path.
:::

:::theorem "closure-origin-fifth" (parent := "execution") (uses := "closure-origin-example, closure-origin-rootargs, return-post") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.projection_counted") (autoDeps := false)
For both checked projections the header at the fifth Wasm step has two owners and one captured field. The exported call returns a single word decoding to the chosen input for every encodable pair.
:::

:::proof "closure-origin-fifth" (uses := "closure-origin-accepted, closure-origin-countreturn, closure-origin-headerpath, closure-origin-decoding")
Split the schedule just after the increment. Evaluate its balance and decode the result of the same compiled export using the return relation.
:::

# Checking the generated schedule
%%%
tag := "closure-schedule-check"
%%%

:::theorem "closure-origin-uniqueops" (parent := "execution") (uses := "closure-origin-family") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.collected_nodup, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.importKeys_nodup, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.noDuplicate_importKeys") (autoDeps := false)
The generated runtime operations and their import keys have no duplicates.
:::

:::proof "closure-origin-uniqueops"
The collector extends its array only for a key absent from the accumulated set. Mapping the resulting operations to runtime keys preserves distinctness.
:::

:::theorem "closure-origin-uniquenames" (parent := "execution") (uses := "closure-origin-family") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.import_names_unique") (autoDeps := false)
Distinct import positions give distinct names.
:::

:::proof "closure-origin-uniquenames" (uses := "closure-origin-members")
Classify the stems of the collected operations and recover the import index from each generated name.
:::

:::theorem "closure-origin-tables" (parent := "execution") (uses := "closure-origin-family") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.symbolicModule_closureDispatch, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.symbolicModule_closureDescriptors") (autoDeps := false)
The dispatch table contains the projection followed by the entry point. Its sole capture descriptor describes one object.
:::

:::proof "closure-origin-tables" (uses := "closure-origin-collector")
Count updates contribute neither a closure target nor a descriptor. Evaluate the remaining collector on the fixed operations.
:::

:::theorem "closure-origin-opchecks" (parent := "execution") (uses := "closure-origin-family") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.validateOperations_ok, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.validateImportPrefix_ok, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.imports_filterMap_declaration?_eq_empty") (autoDeps := false)
The runtime operations and their import prefix pass validation. No import stands for a declared function.
:::

:::proof "closure-origin-opchecks" (uses := "closure-origin-members, closure-origin-lowered")
Use the collected ABI bounds and exclude operations that need a separate closure declaration. The indexed import map supplies each expected signature.
:::

:::theorem "closure-origin-tablelookup" (parent := "execution") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.mem_collectClosureDispatch_of_closureTarget?, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.mem_collectClosureDescriptors_of_closureDescriptor?, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.hashSetOfArray_collectClosureDispatch_contains, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.hashSetOfArray_collectClosureDescriptors_contains") (autoDeps := false)
Every closure target or capture descriptor extracted from a runtime operation is found in the corresponding collected table and its lookup set.
:::

:::proof "closure-origin-tablelookup"
Follow the insertion through the fold. A duplicate leaves the earlier occurrence in place. Transfer membership to the set built from the array.
:::

:::theorem "closure-origin-hostlookup" (parent := "execution") (uses := "closure-origin-family") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.checkIndex_callSignature?_runtime, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.checkIndex_callSignature?_runtime_of_mem, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.checkIndex_callSignature?_step, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.checkIndex_callSignature?_inc, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.checkIndex_callSignature?_dec, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.checkIndex_callSignature?_fixed, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.checkIndex_callSignature?_partialOp, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.checkIndex_callSignature?_fieldOp, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.checkIndex_callSignature?_closureMatches") (autoDeps := false)
The symbolic checker finds the correct signature for every scheduled update and every operation used by either dispatch arm.
:::

:::proof "closure-origin-hostlookup" (uses := "closure-origin-members")
Locate each operation in the collected runtime table and evaluate the runtime case of the signature lookup.
:::

:::theorem "closure-origin-declchecks" (parent := "execution") (uses := "closure-origin-family") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.checkIndex_callSignature_project, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.checkIndex_callSignature_main, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.lazyCacheInitializers_valid, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.projectRow_valid, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.functionNames_eq, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.functionNames_nodup, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.functionNames_firstDuplicate") (autoDeps := false)
The two declaration names are distinct and both signatures are available. The projection body and the empty lazy initializer list pass validation.
:::

:::proof "closure-origin-declchecks"
Evaluate the fixed declarations independently of the import array, splitting on the selected parameter.
:::

:::theorem "closure-origin-hostorder" (parent := "execution") (uses := "closure-origin-family") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.resolved_schedule") (autoDeps := false)
Given symbolic validation, host resolution succeeds and preserves the exact order of the import keys.
:::

:::proof "closure-origin-hostorder" (uses := "closure-origin-members")
Classify each imported operation, establish that a resolver exists for it and carry the keys through the resolution loop.
:::

:::theorem "closure-origin-countflow" (parent := "execution") (uses := "closure-origin-expected") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.checkInstructions_countCode_stack, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.checkInstructions_countCode, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.checkInstructions_countCode_append_eq, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.checkInstructions_countCode_append") (autoDeps := false)
With the closure local and update signatures in scope, the count prefix preserves any incoming stack and contributes no branch exits.
:::

:::proof "closure-origin-countflow"
Each load supplies exactly the object consumed by the following call. Induct over the schedule and compose with the remaining code.
:::

:::theorem "closure-origin-dispatchflow" (parent := "execution") (uses := "closure-origin-expected") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.checkInstructions_dispatch") (autoDeps := false)
Given the local kinds and call signatures, the dispatcher checks from the empty stack to a single object.
:::

:::proof "closure-origin-dispatchflow"
Check the partial and saturated arms for both declarations. Each returning arm writes the result local. The unmatched branch is unreachable.
:::

:::definition "closure-origin-checkcontext" (parent := "execution") (uses := "closure-origin-family") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.countCheckContext") (autoDeps := false)
The entry checker uses the generated index together with the two arguments, closure and result locals.
:::

:::theorem "closure-origin-entryflow" (parent := "execution") (uses := "closure-origin-checkcontext, closure-origin-expected") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.countCheckContext_callSignature, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.countCheckContext_results, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.countCheckContext_labels, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.countCheckContext_localKind_u, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.countCheckContext_localKind_p, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.countCheckContext_localKind_c, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.countCheckContext_localKind_r, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.entryRow_collectLabels, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.checkInstructions_capture, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.checkInstructions_return, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.validateEntryRow") (autoDeps := false)
The entry body validates given the capture signature and the stack effects of its count and dispatch segments.
:::

:::proof "closure-origin-entryflow"
Compute the local kinds and labels. Compose the capture store, the two intermediate stack effects and the final return.
:::

:::theorem "closure-origin-hostindices" (parent := "execution") (uses := "closure-origin-family") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.runtimeOp_callIndex, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.instruction_call_runtime_of_callIndex, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.runtimeOp_call_adapt") (autoDeps := false)
Every collected runtime operation has an in-bounds numeric index naming an import with its key and signature. A symbolic call adapts to a call at this index.
:::

:::proof "closure-origin-hostindices"
Look up the runtime key in the generated imports and use the exact row at the resulting index.
:::

:::theorem "closure-origin-updateindices" (parent := "execution") (uses := "closure-origin-family, closure-origin-expected") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.countCode_adapt_of_callIndices, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.schedule_countCode_adapt_symbolicModule, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.countCode_adapt_iff_callIndices") (autoDeps := false)
Adapting the count segment succeeds exactly when each update has a call index. For the generated module the numeric sequence exists in schedule order.
:::

:::proof "closure-origin-updateindices" (uses := "closure-origin-members, closure-origin-hostindices, closure-origin-countindices")
Pair each step with its import, preserving repeated occurrences. Conversely invert adaptation at each position to recover the required lookup.
:::

:::definition "closure-origin-branchtape" (parent := "execution") (uses := "closure-origin-expected") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.dispatchBranchTape, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.dispatchTape") (autoDeps := false)
The numeric dispatcher nests the two candidate tests. A successful saturated call uses the declaration index following the imports, offset by one for the entry point.
:::

:::theorem "closure-origin-branchindices" (parent := "execution") (uses := "closure-origin-family, closure-origin-branchtape") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.instructions_dispatch_of_callIndices, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.instructions_dispatch_symbolicModule, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.exists_instructions_dispatch_symbolicModule") (autoDeps := false)
For the eight runtime lookups and the two declaration indices, adaptation yields exactly the numeric dispatcher.
:::

:::proof "closure-origin-branchindices" (uses := "closure-origin-hostindices, closure-origin-members, closure-origin-pairindices")
Adapt the local accesses and calls in each branch. The generated runtime table supplies all eight lookups.
:::

:::definition "closure-origin-physical" (parent := "execution") (uses := "closure-origin-family") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.physicalModule") (autoDeps := false)
For a supplied entry body the physical module has the generated imports, the projection and entry functions, and their two exports.
:::

:::theorem "closure-origin-adaptentry" (parent := "execution") (uses := "closure-origin-physical, closure-origin-family") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.adapt_entryRow, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.adapt_symbolicModule") (autoDeps := false)
Given symbolic validation, successful entry translation and physical validation, the adapter produces this module.
:::

:::proof "closure-origin-adaptentry"
Evaluate adaptation of the fixed projection, parameters and exports. Substitute the translated entry body and apply the physical check.
:::

:::theorem "closure-origin-multiplicity" (parent := "execution") (uses := "closure-origin-family") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.runtimeOperations_size_eq, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.imports_size_eq, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.lowered_schedule_exact, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.runtimeOperations_size_le_unit, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.runtimeOperations_size_eq_ten_of_unit_both") (autoDeps := false)
There are eight fixed imports and one more for each distinct direction and amount in the schedule. Unit updates need at most ten imports, exactly ten when both directions occur.
:::

:::proof "closure-origin-multiplicity" (uses := "closure-origin-uniqueops, closure-origin-members, closure-origin-lowered")
The step operation map is injective and its image is disjoint from the eight dispatch operations. Compare the duplicate-free lists by membership and take lengths.
:::

:::theorem "closure-origin-schedulestructure" (parent := "execution") (uses := "closure-origin-family") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.schedule_shape") (autoDeps := false)
The symbolic module passes the complete shape check for every schedule in the family.
:::

:::proof "closure-origin-schedulestructure" (uses := "closure-origin-declchecks, closure-origin-uniqueops, closure-origin-uniquenames, closure-origin-tables, closure-origin-opchecks, closure-origin-tablelookup")
Combine the name, key, prefix and declaration checks. For each collected operation look up any required target and descriptor in the generated tables.
:::

:::theorem "closure-origin-schedulevalid" (parent := "execution") (uses := "closure-origin-family") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.entry_schedule_valid, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.schedule_valid") (autoDeps := false)
The entry function and the entire symbolic module validate for either projection and every balanced schedule.
:::

:::proof "closure-origin-schedulevalid" (uses := "closure-origin-entryflow, closure-origin-countflow, closure-origin-dispatchflow, closure-origin-hostlookup, closure-origin-declchecks, closure-origin-schedulestructure")
Instantiate the stack checks with the actual signature index. Combine both validated functions with the module shape and initializer checks.
:::

:::definition "closure-origin-indices" (parent := "execution") (uses := "closure-origin-family, closure-origin-branchtape") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.ScheduleIndices, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.ScheduleIndices.body") (autoDeps := false)
A numeric entry records the eight dispatch indices and a list of update indices paired pointwise with the schedule. Its code concatenates capture, updates, dispatch and return.
:::

:::theorem "closure-origin-numeric" (parent := "execution") (uses := "closure-origin-indices") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.numeric_schedule") (autoDeps := false)
Every generated entry translates to the body of such an index assignment.
:::

:::proof "closure-origin-numeric" (uses := "closure-origin-branchindices, closure-origin-updateindices, closure-origin-hostindices, closure-origin-countlayout")
Reuse the partial application index in the capture prefix. Append the adapted count and dispatch segments, then the store, load and return.
:::

:::theorem "closure-origin-physicalgap" (parent := "execution") (uses := "closure-origin-physical, closure-origin-indices") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.schedule_accepted") (autoDeps := false)
Physical validation of the indexed bodies suffices for checked compilation of the source, with the predicted symbolic module, import order and physical code.
:::

:::proof "closure-origin-physicalgap" (uses := "closure-origin-lowered, closure-origin-schedulevalid, closure-origin-hostorder, closure-origin-numeric, closure-origin-adaptentry")
Choose the translated indices, apply the physical hypothesis to their body and compose adaptation with symbolic lowering and host resolution.
:::

:::theorem "closure-origin-distinctpath" (parent := "execution") (uses := "closure-origin-trial, closure-origin-checkpoint, return-post") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.distinct_count_path") (autoDeps := false)
For checked compilation and encodable inputs, the capture checkpoint and export result follow when the distinct imports fit the index space. No bound on the number of repetitions is needed.
:::

:::proof "closure-origin-distinctpath" (uses := "closure-origin-multiplicity, closure-origin-root, closure-origin-capturepath, closure-origin-countreturn")
Use the exact import count at the generated entry. Continue from capture through every update and both returns to obtain the refined result.
:::

# Validating the Wasm and returning the selected input
%%%
tag := "closure-physical-check"
%%%

:::theorem "closure-origin-physicalinterface" (parent := "execution") (uses := "closure-origin-physical") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.physical_project_sig, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.physical_main_sig, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.physical_interface") (autoDeps := false)
The two function indices immediately after the imports both have two word parameters and one word result. The exported interface validates.
:::

:::proof "closure-origin-physicalinterface"
Subtract the length of the import list at each index. Check the two distinct export names and the absence of a start function.
:::

:::theorem "closure-origin-physicalruntime" (parent := "execution") (uses := "closure-origin-physical, closure-origin-family") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.physical_runtime_sig") (autoDeps := false)
A runtime call index gives the exact physical signature obtained by translating the operation’s parameter and result kinds.
:::

:::proof "closure-origin-physicalruntime"
Recover the runtime import by its key and read its translated signature in the low part of the function index space.
:::

:::theorem "closure-origin-counttypes" (parent := "execution") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.physical_count_types") (autoDeps := false)
When each count call consumes one word with no result, checking the numeric count sequence before a continuation gives the same answer as checking that continuation alone.
:::

:::proof "closure-origin-counttypes"
The load pushes one word and the call consumes it. Induction removes the update pairs without changing the stack or local initialization.
:::

:::theorem "closure-origin-capturetypes" (parent := "execution") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.physical_capture_types, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.physical_return_tail_types") (autoDeps := false)
The capture prefix initializes local two. The final load, store, load and return leave the type checker with an empty stack and a return transfer.
:::

:::proof "closure-origin-capturetypes"
Compute the capture with its unary signature and thread the initialized locals through the final store.
:::

:::theorem "closure-origin-partialtypes" (parent := "execution") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.physical_partial_types, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.physical_unreachable_types") (autoDeps := false)
An underapplication with a unary word signature writes local three. The exhausted matcher list instead produces an unreachable state.
:::

:::proof "closure-origin-partialtypes"
Evaluate the unary call and store, and check the unreachable instruction separately. Both checks produce explicit states.
:::

:::theorem "closure-origin-saturatedtypes" (parent := "execution") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.physical_saturated_types") (autoDeps := false)
The saturated arm type checks with a unary field operation and a binary declaration. Its result initializes local three.
:::

:::proof "closure-origin-saturatedtypes"
Load the capture by calling the field operation, push the second input and consume both operands in the declaration call.
:::

:::theorem "closure-origin-matchtypes" (parent := "execution") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.physical_match_types") (autoDeps := false)
If both arms of a zero-result matcher check with empty stacks and no outgoing transfers, checking the continuation resumes with the original state.
:::

:::proof "closure-origin-matchtypes"
Consume the condition word. The branches introduce no result types or outward transfers, and the merge restores the enclosing initialization set.
:::

:::theorem "closure-origin-physicaldepth" (parent := "execution") (uses := "closure-origin-indices") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.physical_depth") (autoDeps := false)
The numeric entry passes branch-depth validation at depth zero.
:::

:::proof "closure-origin-physicaldepth"
Induct over the flat count prefix and descend through the nested candidate tests, increasing the label depth at each conditional.
:::

:::theorem "closure-origin-countrefs" (parent := "execution") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.physical_refs_append, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.physical_count_refs") (autoDeps := false)
Reference checks compose under concatenation. The count tape uses only local two and its listed call targets.
:::

:::proof "closure-origin-countrefs"
Split the recursive instruction traversal at concatenation and use the signature at each scheduled call index.
:::

:::theorem "closure-origin-branchrefs" (parent := "execution") (uses := "closure-origin-branchtape") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.physical_unreachable_refs, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.physical_branch_refs, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.physical_dispatch_refs") (autoDeps := false)
With all ten call targets present, every nested dispatch instruction has valid references for a four-local frame.
:::

:::proof "closure-origin-branchrefs"
Check each arm of a candidate with its continuation. Start with the unreachable tail and apply the candidate check twice.
:::

:::theorem "closure-origin-modulechecks" (parent := "execution") (uses := "closure-origin-physical") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.physical_validate") (autoDeps := false)
Interface, instruction references, branch depths and function type checks suffice to validate the physical module.
:::

:::proof "closure-origin-modulechecks"
The module has no tables, data, globals or heap types. Discharge the remaining validation loops using the reference cases and both function checks.
:::

:::definition "closure-origin-numericproject" (parent := "execution") (uses := "closure-origin-physical") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.projectionFunc") (autoDeps := false)
The first physical function loads one of its two parameters and returns it.
:::

:::theorem "closure-origin-projectchecks" (parent := "execution") (uses := "closure-origin-numericproject") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.projectionFunc_physicalRefs, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.projectionFunc_checkBranchDepth, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.projectionFunc_checkTypes, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.projectionFunc_checkFuncStraight") (autoDeps := false)
Either projection has valid references and depth and produces an explicit final type state accepted by the function checker.
:::

:::proof "closure-origin-projectchecks"
Both choices load an initialized word. The return transfers to the function label with an empty operand stack.
:::

:::theorem "closure-origin-directions" (parent := "execution") (uses := "closure-origin-family") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.steps_eraseDups_length_eq_directional, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.imports_size_eq_directional, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.steps_eraseDups_length_le_two_mul_distinct_amounts") (autoDeps := false)
Count the distinct increment amounts and decrement amounts separately. Each magnitude contributes at most two imports.
:::

:::proof "closure-origin-directions" (uses := "closure-origin-multiplicity")
Partition the duplicate-free steps by direction. Each resulting list of distinct amounts is contained in the list of all distinct amounts.
:::

:::theorem "closure-origin-amounts" (parent := "execution") (uses := "closure-origin-family") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.steps_eraseDups_length_le_of_amount_le, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.steps_eraseDups_length_le_of_pos_amount_le, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.distinct_count_le_uint32_of_amount_le, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.physical_func_count_le_uint32_of_amount_le, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.distinct_count_le_uint32_of_pos_amount_le, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.physical_func_count_le_uint32_of_pos_amount_le, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.distinct_count_le_uint32_of_unit") (autoDeps := false)
If all amounts are at most a given bound, each direction needs at most that bound plus one import. Positive amounts save one possible value per direction. Unit updates fit regardless of the number of repetitions.
:::

:::proof "closure-origin-amounts" (uses := "closure-origin-directions, closure-origin-multiplicity")
Count subsets of the bounded natural numbers. Reserve eight slots for the fixed imports, and two more when also bounding the declaration indices.
:::

:::theorem "closure-origin-finaltypes" (parent := "execution") (uses := "closure-origin-physical") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.physical_entry_straight_iff, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.physical_entry_straight_reject_iff, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.physical_entry_straight") (autoDeps := false)
After the type checker returns a state, the entry accepts a single compatible word or an unreachable state with an empty stack. Any other such state fails the result check.
:::

:::proof "closure-origin-finaltypes"
Evaluate the arity check and the compatibility test for the sole word result, including the polymorphic stack type.
:::

:::theorem "closure-origin-stepindices" (parent := "execution") (uses := "closure-origin-indices") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.physical_step_sigs") (autoDeps := false)
Under the runtime signature lookup law each count index consumes one word without producing a result. Two positions use the same index exactly when their updates agree.
:::

:::proof "closure-origin-stepindices"
Read both positions in the pointwise pairing. An equal index fixes the runtime key and thus direction and amount. Equal operations give identical lookups.
:::

:::theorem "closure-origin-physicalsize" (parent := "execution") (uses := "closure-origin-indices") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.ScheduleIndices.body_length, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.ScheduleIndices.body_allInstrs_length, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.repeated_steps_grow_code_preserve_imports, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.append_existing_steps_grow_code_preserve_imports") (autoDeps := false)
The entry contains ten top-level instructions and thirty-six instructions counting nested arms, plus two per update in either measure. Repeating existing updates lengthens the code while preserving the number of imports.
:::

:::proof "closure-origin-physicalsize" (uses := "closure-origin-multiplicity")
Count both arms recursively and use the pointwise pairing for the numeric updates. Appending existing steps preserves the set of distinct operations.
:::

:::theorem "closure-origin-branchtypes" (parent := "execution") (uses := "closure-origin-branchtape") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.physical_branch_types") (autoDeps := false)
A complete candidate preserves the checker state before the continuation when its fallback checks with no results or outgoing transfers.
:::

:::proof "closure-origin-branchtypes" (uses := "closure-origin-partialtypes, closure-origin-saturatedtypes, closure-origin-matchtypes")
First merge the saturated arm with the fallback, then merge that result with the partial application arm.
:::

:::theorem "closure-origin-entrytypes" (parent := "execution") (uses := "closure-origin-indices, closure-origin-physical") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.physical_entry_types") (autoDeps := false)
The full entry produces an explicit final state with a return transfer, all four locals initialized and an empty operand stack.
:::

:::proof "closure-origin-entrytypes" (uses := "closure-origin-branchtypes, closure-origin-partialtypes, closure-origin-physicalruntime, closure-origin-physicalinterface, closure-origin-counttypes, closure-origin-capturetypes, closure-origin-stepindices")
Check both candidates using their actual import and declaration signatures. Prepend the count sequence and capture, then use the exact return state. This rules out early success for an unhandled instruction.
:::

:::theorem "closure-origin-entryrefs" (parent := "execution") (uses := "closure-origin-indices, closure-origin-physical") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.physical_entry_refs") (autoDeps := false)
Every instruction in the generated entry uses in-scope references, including the alternatives skipped at execution.
:::

:::proof "closure-origin-entryrefs" (uses := "closure-origin-physicalruntime, closure-origin-physicalinterface, closure-origin-stepindices, closure-origin-countrefs, closure-origin-branchrefs")
Resolve all ten dispatch calls and every update. Compose the resulting reference checks with the fixed capture and return segments.
:::

:::theorem "closure-origin-physicalvalid" (parent := "execution") (uses := "closure-origin-indices, closure-origin-physical") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.physical_schedule_valid") (autoDeps := false)
Talos validates the physical module for every assignment of indices satisfying the compiler lookups.
:::

:::proof "closure-origin-physicalvalid" (uses := "closure-origin-physicalinterface, closure-origin-modulechecks, closure-origin-projectchecks, closure-origin-entryrefs, closure-origin-physicaldepth, closure-origin-entrytypes, closure-origin-finaltypes")
Apply the interface check and the two sets of function checks. The final state of the entry meets the single-result return criterion.
:::

:::theorem "closure-origin-scheduledreturn" (parent := "execution") (uses := "closure-origin-trial, closure-origin-rootargs, return-post") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.projection_schedule_returns") (autoDeps := false)
For either projection and any schedule that keeps the closure live within the header bound, compilation succeeds once for all input pairs. If the distinct imports fit, source execution returns at fuel equal to the schedule length plus eight and above. For encodable inputs the Wasm export preserves any caller stack suffix and returns a word decoding to the selected input.
:::

:::proof "closure-origin-scheduledreturn" (uses := "closure-origin-physicalvalid, closure-origin-physicalgap, closure-origin-multiplicity, closure-origin-concrete, closure-origin-decoding")
Supply physical validation to the compiler check before choosing the inputs. The exact import count gives the index bound. Use the checked pair execution and decode the word in its final store.
:::

# Where object-family calls exceed directional admission
%%%
tag := "closure-object-boundary"
%%%

:::definition "closure-origin-receivers" (parent := "execution") (uses := "closure-origin-example") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape.receiver, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape.kind, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape.target, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape.call, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape.code, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape.caller, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape.source, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape.ctx") (autoDeps := false)
A binary function returns its second argument. The caller captures its first input, applies the closure to its second input and returns the result. Two independent choices determine whether the receiving parameter and the result binder require tagged values. The supplied local and both declared results have general object type.
:::

:::definition "closure-origin-receiverstates" (parent := "execution") (uses := "closure-origin-receivers, closure-origin-trial") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.pair, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape.start, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape.atCall, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape.pending, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape.inside, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape.finished, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape.entryBody") (autoDeps := false)
Use two immediate tags, one capture and no intervening count operations. The named entry reaches the call with a live closure at location zero, then consumes it and enters the projection.
:::

:::definition "closure-origin-receiverrows" (parent := "execution") (uses := "closure-origin-receivers, closure-origin-expected") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape.targetRow, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape.callCode, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape.callerRow") (autoDeps := false)
The expected symbolic rows include the generated closure dispatcher. Each effective result follows the type of the returned local.
:::

:::theorem "closure-origin-receiverkinds" (parent := "execution") (uses := "closure-origin-receivers") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape.findDecl?_project, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape.findDecl?_main, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape.target_declarationParameterKinds?, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape.target_addDeclarationParams, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape.target_effectiveDeclarationResultKind?, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape.caller_declarationParameterKinds?, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape.caller_addDeclarationParams, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape.caller_effectiveDeclarationResultKind?") (autoDeps := false)
Lookup finds exactly the two named declarations. The parameter kinds in the caller are general, while the callee’s second parameter has the chosen receiving kind. The callee and caller return kinds follow the parameter and binder choices respectively.
:::

:::proof "closure-origin-receiverkinds"
Compute parameter insertion and effective result inference for each pair of annotations.
:::

:::theorem "closure-origin-receiversupport" (parent := "execution") (uses := "closure-origin-receivers") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape.validated, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape.supported") (autoDeps := false)
All four programs pass source support validation.
:::

:::proof "closure-origin-receiversupport" (uses := "closure-origin-receiverkinds")
Check each declaration, including the general arguments at the compatible call, and establish closure flow and reuse safety.
:::

:::theorem "closure-origin-receiverselection" (parent := "execution") (uses := "closure-origin-receivers, closure-origin-receiverstates, closure-origin-sites") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape.papCoverage_iff, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape.papCoverage_project, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape.filteredCandidates_project, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape.target_mem_filteredCandidates_project, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape.target_mem_closureCandidates_of_coverage, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape.target_mem_closureCandidates_project, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape.initialArgs_sufficient") (autoDeps := false)
A filter covers the program exactly when it includes the projection. Selecting just the projection retains that declaration. The entry receives enough arguments.
:::

:::proof "closure-origin-receiverselection"
Inspect the sole partial application. The remaining call and returns contain no such allocation. Evaluate the selected declaration list and the arity of main.
:::

:::theorem "closure-origin-receiverentry" (parent := "execution") (uses := "closure-origin-receiverstates") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape.start_step, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape.entryBody_step, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape.reach_call") (autoDeps := false)
For every source implementation the named entry reaches the application in exactly two transitions.
:::

:::proof "closure-origin-receiverentry"
Bind both parameters, then allocate the singleton closure and bind its address.
:::

:::theorem "closure-origin-receiverenter" (parent := "execution") (uses := "closure-origin-receiverstates") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape.stage_step, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape.take_closure, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape.enter_step") (autoDeps := false)
Staging the call and taking the closure enter the projection after two more transitions.
:::

:::proof "closure-origin-receiverenter"
Read the argument in the caller, release the unique owner and bind the capture and the supplied argument in the callee.
:::

:::theorem "closure-origin-receiveryield" (parent := "execution") (uses := "closure-origin-receiverstates") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape.finish_steps, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape.coreStep_finished") (autoDeps := false)
From the projection, three transitions yield the supplied tag. An inspection of that state returns the observation.
:::

:::proof "closure-origin-receiveryield"
Return to the saved frame, bind the result and yield it. The empty continuation makes the yield terminal.
:::

:::theorem "closure-origin-receiverrun" (parent := "execution") (uses := "closure-origin-receiverstates") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape.source_steps, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape.source_result") (autoDeps := false)
All four programs return the second tag with the consumed heap at fuel eight and above. Below eight they run out of fuel.
:::

:::proof "closure-origin-receiverrun" (uses := "closure-origin-receiverentry, closure-origin-receiverenter, closure-origin-receiveryield, source-run-fuel-threshold, source-run-resume")
Concatenate the entry, staged transfer and return paths and apply the exact fuel criterion.
:::

:::theorem "closure-origin-receiverlocal" (parent := "execution") (uses := "closure-origin-receiverrows") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape.checkedAbiKind_call, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape.resultLocal_call, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape.compileLetValue_call") (autoDeps := false)
The result local has the binder kind. Compilation at the variable call produces the specified dispatcher.
:::

:::proof "closure-origin-receiverlocal"
Look up the closure and supplied variable in the caller context, then specialize the variable-call lowering equation.
:::

:::definition "closure-origin-receiversite" (parent := "execution") (uses := "closure-origin-receiverlocal, closure-origin-receiverstates") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape.site") (autoDeps := false)
The W6 site stores the heap reference, supplied argument, result kind and their actual lookup, evaluation and compilation equations.
:::

:::definition "closure-origin-receiverbranch" (parent := "execution") (uses := "closure-origin-receivers, closure-origin-expected") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape.branchesFor") (autoDeps := false)
Each declaration contributes a partial and a saturated alternative. A partial application uses the requested binder kind as its result kind.
:::

:::theorem "closure-origin-receiverdispatch" (parent := "execution") (uses := "closure-origin-receiverbranch, closure-origin-receiverrows") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape.callCode_eq_dispatch, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape.callCode_eq_of_taggedBinder_eq") (autoDeps := false)
The dispatcher contains all four alternatives. It is independent of the receiving parameter choice at fixed binder kind.
:::

:::proof "closure-origin-receiverdispatch" (uses := "closure-origin-receiverkinds")
At zero captures, check the partial application. At one capture, both receiving kinds accept a general argument under object-family compatibility.
:::

:::definition "closure-origin-receiverimports" (parent := "execution") (uses := "closure-origin-receivers, closure-origin-expected") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape.operations") (autoDeps := false)
The capture uses a general result. The partial alternative for the projection can reuse that import only with a general binder.
:::

:::theorem "closure-origin-receiverorder" (parent := "execution") (uses := "closure-origin-receiverimports, closure-origin-receiverrows") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape.collected, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape.operations_wellFormed, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape.operations_size") (autoDeps := false)
The collector produces eight well-formed operations for a general binder and nine for a tagged binder.
:::

:::proof "closure-origin-receiverorder" (uses := "closure-origin-receiverdispatch")
Follow first use through the nested branches. For a tagged binder the partial operation in the first alternative has a different key from the capture.
:::

:::theorem "closure-origin-receivertarget" (parent := "execution") (uses := "closure-origin-receiverrows") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape.lower_target, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape.source_cache") (autoDeps := false)
The callee lowers to the indicated row, and neither function needs a cache entry.
:::

:::proof "closure-origin-receivertarget" (uses := "closure-origin-receiverkinds")
Use the callee parameter bindings and effective result to compile the return. Inspect both bodies for cached calls.
:::

:::theorem "closure-origin-receiverlower" (parent := "execution") (uses := "closure-origin-receiverrows") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape.lower_caller") (autoDeps := false)
The caller lowers to the indicated row with the captured closure and the result as its two locals.
:::

:::proof "closure-origin-receiverlower" (uses := "closure-origin-receiverkinds, closure-origin-receiverlocal")
Collect the locals, resolve the initial projection and append the compiled application and return.
:::

:::definition "closure-origin-receivermodule" (parent := "execution") (uses := "closure-origin-receiverrows, closure-origin-receiverimports") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape.symbolic") (autoDeps := false)
The predicted module contains the two functions, their exports and the runtime and closure tables generated from the operation list.
:::

:::theorem "closure-origin-receiverlowered" (parent := "execution") (uses := "closure-origin-receivermodule") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape.lowered, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape.generated_context") (autoDeps := false)
Production lowering yields this module. The context used at the call agrees with the function bindings, cache and unrestricted candidate selection.
:::

:::proof "closure-origin-receiverlowered" (uses := "closure-origin-receiversupport, closure-origin-receivertarget, closure-origin-receiverlower, closure-origin-receiverorder")
Substitute both declaration rows into the lowering traversal and apply the operation check. Read the local kinds in binding order.
:::

:::definition "closure-origin-receiverlayout" (parent := "execution") (uses := "closure-origin-receivers, closure-origin-branchtape, closure-origin-numericproject") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape.entryTape, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape.physical") (autoDeps := false)
The predicted physical code uses the same word types for all four programs. The additional import for a tagged binder shifts subsequent numeric calls.
:::

:::theorem "closure-origin-receiverheap" (parent := "execution") (uses := "closure-origin-receiverstates") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape.atCall_ownership, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape.atCall_take, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape.atCall_resolution_take, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape.released_ownership, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape.atCall_capture_bound, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape.atCall_retainCapacity, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape.atCall_finiteRuntimeSafe") (autoDeps := false)
The closure has one owner before the call. Its capture fits, the current step is finite and taking the closure leaves no live cells.
:::

:::proof "closure-origin-receiverheap" (uses := "closure-origin-ownership, closure-origin-retention")
Apply the singleton heap and capture bounds to the tagged input. Inspect the cell after releasing its last owner.
:::

:::theorem "closure-origin-receiverorigin" (parent := "execution") (uses := "closure-origin-receiverstates, closure-origin-sites") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape.atCall_closureOrigin, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape.atCall_closureHeap, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape.atCall_stateOrigin_of_contains, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape.atCall_stateOrigin, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape.released_closureHeap") (autoDeps := false)
A selection containing the projection gives closure provenance at the call. After the take, the live-closure condition holds vacuously.
:::

:::proof "closure-origin-receiverorigin" (uses := "closure-origin-receiverheap")
Identify the sole payload and its target. The remaining code contains no partial application and no live closure survives the transfer.
:::

:::theorem "closure-origin-receiverwords" (parent := "execution") (uses := "closure-origin-receivers") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape.physicalValueRel_tagged_immediate, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape.physicalValueRel_tagged_iff_word32, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape.physicalValueRel_tagged_iff, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape.physicalValueRel_kind_iff, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape.physicalValueRel_tobject_iff_tagged, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape.physicalValueRel_tagged_eq_immediate_of_not_promoted, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape.physicalValueRel_tagged_eq_immediate_of_odd, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape.semanticValueAtAbi_tagged") (autoDeps := false)
For a semantic tag the same physical word represents the value at either receiving kind. This includes promoted tags. An odd word under a well-formed witness must be the immediate encoding.
:::

:::proof "closure-origin-receiverwords" (uses := "closure-origin-word")
Invert physical refinement to recover the tag representation. Exclude a promoted address by its alignment or by the absence of a witness entry.
:::

:::theorem "closure-origin-receivertransfer" (parent := "execution") (uses := "closure-origin-receiverstates") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape.value_transfer") (autoDeps := false)
The supplied tag satisfies the actual parameter and result binder requirements with no change to the physical arguments.
:::

:::proof "closure-origin-receivertransfer" (uses := "closure-origin-receiverwords")
Use semantic typing of the two arguments to transport the row to the receiving kinds. Apply the representation equivalence to the result.
:::

:::theorem "closure-origin-receiverresolution" (parent := "execution") (uses := "closure-origin-receiverstates, closure-origin-refinement") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape.bindParams_target, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape.target_mem_candidates, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape.resolution_iff_callRefinement") (autoDeps := false)
With the known parameter row, resolution at this heap is equivalent to directional refinement at the split after one capture.
:::

:::proof "closure-origin-receiverresolution" (uses := "closure-origin-resolution")
Establish the exact parameter binding and selected target. Instantiate the resolution criterion with the unique live payload.
:::

:::theorem "closure-origin-receiverrule" (parent := "execution") (uses := "closure-origin-receiverstates") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape.call_sourceAdmissionSafeAt_iff") (autoDeps := false)
At this nonempty variable application the source admission rule requires a site and a resolution.
:::

:::proof "closure-origin-receiverrule"
Eliminate all other constructors by the form of the let value. A site with a resolution suffices by the saturated rule.
:::

:::theorem "closure-origin-receivermatcher" (parent := "execution") (uses := "closure-origin-receiversite, closure-origin-matcher, closure-origin-refinement") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape.target_hasCallMatcher, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape.target_callRefinement_iff") (autoDeps := false)
The saturated matcher is present in every case. Directional refinement holds exactly when both receivers are general.
:::

:::proof "closure-origin-receivermatcher" (uses := "closure-origin-receiverkinds, closure-origin-receiverdispatch")
Locate the second candidate for the projection. A tagged parameter rejects the general argument kind. With a general parameter, a tagged result binder rejects the effective general result kind.
:::

:::theorem "closure-origin-receiveradmission" (parent := "execution") (uses := "closure-origin-receiversite, closure-origin-receiverstates") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape.callResolution_iff, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape.sourceAdmissionSafeAt_iff, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape.schemaAdmission_iff") (autoDeps := false)
Both ordinary and schema-indexed admission hold exactly when the parameter and result binder are general.
:::

:::proof "closure-origin-receiveradmission" (uses := "closure-origin-unique, closure-origin-receiverresolution, closure-origin-receiverrule, closure-origin-receivermatcher")
Uniqueness forces every reconstruction to use the same site. Apply the directional criterion. The schema-specific field rules do not apply to a variable call.
:::

:::theorem "closure-origin-receiverreconstruction" (parent := "execution") (uses := "closure-origin-receiverstates, closure-origin-witness") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape.reconstructed") (autoDeps := false)
The actual source transfer reconstructs the call, including its selected declaration and exact saturation.
:::

:::proof "closure-origin-receiverreconstruction" (uses := "closure-origin-reconstruction, closure-origin-receiversupport, closure-origin-receiverorigin, closure-origin-receiverlocal, closure-origin-receiverenter")
Apply reconstruction at the live singleton with no target filter. Supply the two core inspections and the compiled result local.
:::

:::theorem "closure-origin-receiverboundary" (parent := "execution") (uses := "closure-origin-receiverstates, closure-origin-receivermodule, closure-origin-matcher, closure-origin-witness") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape.reached_boundary") (autoDeps := false)
When either receiver is tagged, the supported program lowers and the source returns. It reaches a finite saturated call with a generated matcher, but the current W6 source admission rule fails there.
:::

:::proof "closure-origin-receiverboundary" (uses := "closure-origin-receiversupport, closure-origin-receiverlowered, closure-origin-receiverentry, closure-origin-receiverheap, closure-origin-receiverreconstruction, closure-origin-receivermatcher, closure-origin-receiveradmission, closure-origin-receiverrun")
Combine the reached call with the admission criterion. This isolates a restriction of the proof interface. The independent physical value argument explains why a successful execution can still carry the correct tag.
:::

# Compiler acceptance and the two physical layouts
%%%
tag := "closure-object-acceptance"
%%%

:::theorem "closure-origin-receiverprefix" (parent := "execution") (uses := "closure-origin-receivermodule, closure-origin-receiverimports") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape.import_keys, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape.import_names, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape.import_prefix, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape.operations_valid") (autoDeps := false)
The runtime prefix has unique keys and import names. Each operation passes validation.
:::

:::proof "closure-origin-receiverprefix"
Inspect the two first-use tables. Changing the parameter alone leaves both tables unchanged.
:::

:::theorem "closure-origin-receivershape" (parent := "execution") (uses := "closure-origin-receivermodule") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape.module_shape") (autoDeps := false)
The import checks suffice for module shape validation.
:::

:::proof "closure-origin-receivershape" (uses := "closure-origin-receiverprefix, closure-origin-receiverorder")
Both lists of operations give the same two target names in order and one descriptor for the captured field. The exports name the two internal functions.
:::

:::theorem "closure-origin-receiverindex" (parent := "execution") (uses := "closure-origin-receivermodule, closure-origin-receiverimports") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape.checkIndex_callSignature?_runtime, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape.checkIndex_callSignature?_declaration") (autoDeps := false)
The validator finds a runtime signature exactly for a collected operation. Declaration lookup agrees with the symbolic module.
:::

:::proof "closure-origin-receiverindex" (uses := "closure-origin-receiverorder")
Fold the imported keys into the runtime index. The declaration index has the same lookup rule as the module.
:::

:::theorem "closure-origin-receiverfunctions" (parent := "execution") (uses := "closure-origin-receivermodule, closure-origin-receiverrows") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape.caller_valid, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape.targetRow_valid") (autoDeps := false)
The checker accepts both the projection and the caller with each combination of parameter and binder kinds.
:::

:::proof "closure-origin-receiverfunctions" (uses := "closure-origin-receiverindex")
Evaluate the caller against the indexed signatures, including both alternatives for each candidate. The projection reads its second parameter at the selected kind.
:::

:::theorem "closure-origin-receivervalid" (parent := "execution") (uses := "closure-origin-receivermodule") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape.module_valid, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape.valid") (autoDeps := false)
All four symbolic modules pass validation.
:::

:::proof "closure-origin-receivervalid" (uses := "closure-origin-receivershape, closure-origin-receiverfunctions")
Combine shape validation with the two function checks. There are no lazy initializers.
:::

:::theorem "closure-origin-receiverhosts" (parent := "execution") (uses := "closure-origin-receivermodule, closure-origin-receiverimports") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape.resolved, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape.resolved_keys, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape.resolved_length") (autoDeps := false)
The resolver supplies eight hosts for a general binder and nine for a tagged binder. Their keys follow the operation table exactly.
:::

:::proof "closure-origin-receiverhosts" (uses := "closure-origin-receivervalid, closure-origin-receiverorder")
Evaluate resolution after validation. Import key and length preservation transfer the computed table to the host list.
:::

:::theorem "closure-origin-receivertape" (parent := "execution") (uses := "closure-origin-receivermodule, closure-origin-receiverlayout") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape.symbolic_imports_size, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape.callerRow_body_adapted") (autoDeps := false)
The adapter generates the stated numeric body for each caller. Inserting a ninth import moves both internal function indices.
:::

:::proof "closure-origin-receivertape" (uses := "closure-origin-receiverdispatch, closure-origin-receiverorder")
Expand the two candidate blocks and evaluate instruction adaptation at the actual import offsets.
:::

:::theorem "closure-origin-receiverphysical" (parent := "execution") (uses := "closure-origin-receiverlayout, closure-origin-receivermodule") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape.physical_valid") (autoDeps := false)
The physical module passes the Talos validator in both layouts.
:::

:::proof "closure-origin-receiverphysical"
Check the full modules with each import table. The physical signature of the projection is unchanged when the second parameter is tagged.
:::

:::theorem "closure-origin-receiveradapter" (parent := "execution") (uses := "closure-origin-receiverlayout, closure-origin-receivermodule, closure-origin-receiverrows") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape.adapt_targetRow, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape.adapt_callerRow, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape.adapt_symbolic") (autoDeps := false)
The validated source rows adapt to a projection of the second input and a caller with two local slots. These functions and the imports give exactly the specified physical module.
:::

:::proof "closure-origin-receiveradapter" (uses := "closure-origin-receivervalid, closure-origin-receivertape, closure-origin-receiverphysical")
Both object kinds use the same physical word type. Assemble the functions in declaration order, account for the import prefix in the exports and apply the physical check.
:::

:::theorem "closure-origin-receiveraccepted" (parent := "execution") (uses := "closure-origin-receivers, closure-origin-receivermodule, closure-origin-receiverlayout") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape.accepted") (autoDeps := false)
The checked compiler produces both modules and the resolved hosts for every receiver choice.
:::

:::proof "closure-origin-receiveraccepted" (uses := "closure-origin-receiverlowered, closure-origin-receivervalid, closure-origin-receiverhosts, closure-origin-receiveradapter")
Compose the lowering, adaptation and resolution equations and retain the host order and count.
:::

:::theorem "closure-origin-receiverexport" (parent := "execution") (uses := "closure-origin-receivers, closure-origin-receiverrows, closure-origin-receivermodule") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape.generated_export") (autoDeps := false)
The generated entry is the caller row in the stated context. Its effective result kind is the binder kind.
:::

:::proof "closure-origin-receiverexport" (uses := "closure-origin-canonical, closure-origin-receiversupport, closure-origin-receiverkinds, closure-origin-receiverlowered")
The row paired with the export has the caller's name. This excludes
the projection. Substitute the caller's function bindings in the exact
generated context and read the effective kind from the selected result.
:::

:::theorem "closure-origin-receiverslots" (parent := "execution") (uses := "closure-origin-receiverrows, closure-origin-receiverstates, closure-origin-rootargs") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape.rootSlots, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape.rootOperands") (autoDeps := false)
For encodable inputs, the two argument words in reverse stack order supply the source parameters and the correct physical slots.
:::

:::proof "closure-origin-receiverslots" (uses := "closure-origin-receiverkinds")
Recover the caller bindings and arity from the generated declaration. Relate each immediate word to its tag and read the parameter slots after entry.
:::

:::theorem "closure-origin-receiverworld" (parent := "execution") (uses := "closure-origin-receivermodule, closure-origin-rootargs") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape.cache, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape.initialWorld") (autoDeps := false)
The initial state has empty cache, aligned closure tables and forty bytes available for the one captured word, for any external provider.
:::

:::proof "closure-origin-receiverworld" (uses := "closure-origin-receiverlowered, closure-origin-receivertarget")
Identify the symbolic module by uniqueness of lowering. The initial heap has enough address space for the closure layout with one field.
:::

:::theorem "closure-origin-receiverroot" (parent := "execution") (uses := "closure-origin-receiverrows, closure-origin-rootargs") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape.generated_entry") (autoDeps := false)
The generated export satisfies the LCNF entry condition with the actual arguments and the one-closure reserve.
:::

:::proof "closure-origin-receiverroot" (uses := "closure-origin-receiverexport, closure-origin-receiverslots, closure-origin-receiverworld, closure-origin-rootframe")
Apply the entry frame theorem to the bound parameters, represented arguments and cache facts. The target function has two parameters.
:::

:::theorem "closure-origin-receiverpap" (parent := "execution") (uses := "closure-origin-receivers") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape.code_not_codeStepAdmission, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape.code_not_sourceAdmissionSafeAt, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape.code_not_schemaCodeStepAdmission, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape.code_not_schemaSourceAdmissionSafeAt") (autoDeps := false)
A partial application at the first binding has no case in either current admission rule.
:::

:::proof "closure-origin-receiverpap" (uses := "closure-origin-creation")
Inspect the possible justifications for the binding. Schema-specific field rules do not extend the partial-application cases.
:::

:::theorem "closure-origin-receiverobstruction" (parent := "execution") (uses := "closure-origin-receiverstates") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape.entryBody_not_sourceReadyAt, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape.entryBody_not_schemaSourceReadyAt, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape.not_currentStepAdmission, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape.entry_creation_boundary") (autoDeps := false)
Given a valid entry, the first binding rules out current-step admission and invariant proofs of readiness, including the schema route. The source still returns.
:::

:::proof "closure-origin-receiverobstruction" (uses := "closure-origin-receiverpap, closure-origin-receiverentry, closure-origin-receiverrun")
The first step reaches the capture with the root frame. Any preserved readiness invariant would have to justify that binding. Follow the remaining source steps independently.
:::

:::theorem "closure-origin-receiverfunded" (parent := "execution") (uses := "closure-origin-receiverstates, closure-origin-receiverlayout") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape.accepted_boundary") (autoDeps := false)
Each program compiles and has a funded entry for immediate inputs. The capture obstruction holds even in the general case that passes the later saturation test.
:::

:::proof "closure-origin-receiverfunded" (uses := "closure-origin-receiveraccepted, closure-origin-receiverroot, closure-origin-receiverobstruction, closure-origin-receiveradmission")
Instantiate the obstruction with the generated export and its entry condition. This separates failure at capture from the directional comparison at the next binding.
:::

:::theorem "closure-origin-receivererase" (parent := "execution") (uses := "closure-origin-receivermodule, closure-origin-receiverlayout") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape.physical_eq_of_taggedBinder_eq, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape.resolveHosts_eq_of_taggedBinder, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape.initialStore_eq_shape") (autoDeps := false)
With a fixed binder, changing only the projection parameter preserves the physical module and the resolved hosts. All four programs use the same initial host tables.
:::

:::proof "closure-origin-receivererase" (uses := "closure-origin-receiverorder")
The binder determines the imports and caller instructions. Both layouts give the same closure targets and capture descriptor, and neither has cache declarations.
:::

:::theorem "closure-origin-receivercompiled" (parent := "execution") (uses := "closure-origin-receivers") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape.compiled_erasure") (autoDeps := false)
Changing only the projection parameter preserves the generated Wasm module, host environment and initial store for each provider.
:::

:::proof "closure-origin-receivercompiled" (uses := "closure-origin-receiveraccepted, closure-origin-receivererase, closure-origin-receivervalid")
Use determinism of the checked compiler to identify both layouts. The equality of the resolved host lists uses the two validation results.
:::

:::theorem "closure-origin-receiverreturn" (parent := "execution") (uses := "closure-origin-receivers, closure-origin-receiverstates, closure-origin-rootargs") (tags := "program-instance, retire-after-return") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape.general_binder_return") (autoDeps := false)
With a general binder, both parameter choices return the second tag on Wasm for encodable inputs. The caller stack suffix is preserved.
:::

:::proof "closure-origin-receiverreturn" (uses := "closure-origin-receivercompiled, closure-origin-concrete")
Use the empty update schedule for the all-general program. Transfer its export theorem along the equalities of the physical module, hosts and initial store.
:::

:::theorem "closure-origin-receiverpost" (parent := "execution") (uses := "closure-origin-receivers, closure-origin-receiverstates, return-post") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape.refinedReturnPost_pair_answer") (autoDeps := false)
Suppose the public return condition holds for the second tag at either
the general or the tagged kind. The failure channel is clear and the word
above the caller's suffix decodes to this tag. It is the immediate encoding
or points to a live promoted tag.
:::

:::proof "closure-origin-receiverpost" (uses := "closure-origin-represented-return, closure-origin-receiverwords, closure-origin-decoding")
The second tag inhabits the general kind. Use the represented word to
obtain the return condition at that kind, then apply the pair decoder.
:::

:::theorem "closure-origin-receiverarm" (parent := "execution") (uses := "closure-origin-branchtape") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape.dispatch_run") (autoDeps := false)
Suppose the host creates a closure, the first test misses, the next hits, and field lookup and projection return as specified. Four units of Wasm fuel suffice for the caller body to return the second input.
:::

:::proof "closure-origin-receiverarm"
Step through the nested tests. The selected arm passes the captured field and second input to the projection. Neither the underapplication index nor the remaining candidate code is consulted. This calculation still requires the results of the calls.
:::

# Executing the saturated branch after capture
%%%
tag := "closure-object-execution"
%%%

:::definition "closure-origin-hosttrace" (parent := "execution") (uses := "closure-origin-receiverstates") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape.HostPath") (autoDeps := false)
The path through the host consists of an allocation, a failed zero-capture test, a successful one-capture test and a field read from the saved application. The last read uses the store after consumption.
:::

:::theorem "closure-origin-hostallocate" (parent := "execution") (uses := "closure-origin-receiverstates, closure-origin-receiverlayout, closure-origin-receivermodule") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape.capture_host") (autoDeps := false)
The first host call creates a live closure with the first tag as its sole capture. The updated witness binds source location zero to its address.
:::

:::proof "closure-origin-hostallocate" (uses := "closure-origin-receivershape, closure-origin-receiverwords, unified-reuse-closure-pap-initial, named-entry-warmcapture")
Initialize the witness and reserve forty bytes. The first input is
an immediate, so the warm allocation applies to its exact word.
:::

:::theorem "closure-origin-hostaddress" (parent := "execution") (uses := "closure-origin-receiverlayout, closure-origin-receivermodule") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape.capture_address") (autoDeps := false)
The new closure starts at the initial heap frontier. Its descriptor records the projection, arity two and one general object field.
:::

:::proof "closure-origin-hostaddress" (uses := "named-entry-warmcursor")
Apply the cursor equation to the successful allocation and read the two bindings added to the witness. The new frontier is forty bytes beyond the old one.
:::

:::theorem "closure-origin-hosttests" (parent := "execution") (uses := "closure-origin-receiverstates") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape.closureMatches_zero_miss, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape.closureMatches_one_hit") (autoDeps := false)
The first test leaves the live closure untouched. The second test consumes its sole reference and saves a typed snapshot of the application.
:::

:::proof "closure-origin-hosttests" (uses := "closure-origin-retention, closure-origin-receiverenter")
Compare the requested fixed count with the singleton capture. On the hit, use the semantic take and the retain capacity of the captured tag. The frontier stays fixed.
:::

:::theorem "closure-origin-hostfield" (parent := "execution") (uses := "closure-origin-receiverstates") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape.field_host_proj") (autoDeps := false)
The projection host recovers the first argument from the saved application at the general object kind.
:::

:::proof "closure-origin-hostfield" (uses := "closure-origin-hostaddress, pap-source-snapshot")
The descriptor fixes the field kind in the application relation. Project its zeroth field with the failure channel clear.
:::

:::theorem "closure-origin-hostencoding" (parent := "execution") (uses := "closure-origin-receivers, closure-origin-receivermodule") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape.physicalValueRel_boundClosure_tagged_iff, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape.immediateEncoding_ui32_eq_iff, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape.immediateEncoding_wasmValue_eq_iff, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape.boundClosure_tagged_payload_eq_of_physicalValueRel, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape.not_physicalValueRel_boundClosure_tagged_of_gt_maxImmediatePayload") (autoDeps := false)
With exactly the initial witness extended by this closure, a physical tag exists precisely for an encodable payload. Its word uniquely determines that payload.
:::

:::proof "closure-origin-hostencoding" (uses := "closure-origin-receiverwords")
Binding a closure adds no promoted tags. The remaining immediate encoding is injective because doubling and adding one stay within the word range.
:::

:::theorem "closure-origin-hostpath" (parent := "execution") (uses := "closure-origin-hosttrace, closure-origin-receiverlayout, closure-origin-receivermodule") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape.host_path") (autoDeps := false)
Every encodable first argument supplies the four host results. The saved field has exactly the original word, even after the closure has been consumed.
:::

:::proof "closure-origin-hostpath" (uses := "closure-origin-hostallocate, closure-origin-hostaddress, named-entry-warmapply, closure-origin-hostencoding")
Use the live singleton and its address to apply the warm match and
projection. Its frame relates the two stores. The initial witness
forces the projected word to equal the first input.
:::

:::theorem "closure-origin-hostconsumed" (parent := "execution") (uses := "closure-origin-receiverstates, closure-origin-receivers") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape.consumed_executionState, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape.consumed_returnPost_of_executionState") (autoDeps := false)
The post-match store represents the consumed source heap. For an encodable second input its immediate word satisfies the return relation at either binder kind and decodes to the same tag.
:::

:::proof "closure-origin-hostconsumed" (uses := "closure-origin-receiverwords, named-entry-warmread, closure-origin-word")
The match preserves the provider, tables and heap frontier. The consumed
closure adds no constructor fields. Apply the warm return result to
the immediate second input and identify its exact word.
:::

:::theorem "closure-origin-hostreleased" (parent := "execution") (uses := "closure-origin-receiverstates") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape.consumed_closure_dead") (autoDeps := false)
The old address has a canonical freed header with zero reference count. A subsequent match at that address traps with a dead-object error.
:::

:::proof "closure-origin-hostreleased"
Use the mapped dead source cell to obtain its freed header. Bound its extent by the witness region, then evaluate the failing live-header read in the matcher.
:::

:::definition "closure-origin-hostslots" (parent := "execution") (uses := "closure-origin-receivers") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape.liveSlots") (autoDeps := false)
Only four import slots are needed. The first two are fixed. The last two move one position when the binder is tagged.
:::

:::definition "closure-origin-hostcalls" (parent := "execution") (uses := "closure-origin-receiverlayout, closure-origin-receivermodule") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape.Calls") (autoDeps := false)
The numeric form of the host path records the four Wasm calls on the actual module. Each import is callable at any fuel.
:::

:::theorem "closure-origin-hostunary" (parent := "execution") (uses := "closure-origin-receiverlayout, closure-origin-receiverimports, closure-origin-receivermodule") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape.run_unary_host_tail, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape.run_unary_host") (autoDeps := false)
A resolved unary import with one result executes its host operation and preserves the remaining operand stack.
:::

:::proof "closure-origin-hostunary"
Follow the operation to its runtime import and resolved host at the same index. The signature fixes the number of input and output words.
:::

:::theorem "closure-origin-hostindicesused" (parent := "execution") (uses := "closure-origin-receiverimports") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape.partialOp_slot, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape.closureMatchesZero_slot, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape.closureMatchesOne_slot, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape.fieldOp_slot, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape.tagged_extra_partialApply_distinct") (autoDeps := false)
The four used positions have the required unary signatures and host implementations. The extra tagged partial application is distinct from each operation on this path.
:::

:::proof "closure-origin-hostindicesused"
Read the two operation tables at the indicated indices and check the resolver on each operation.
:::

:::theorem "closure-origin-hostnumeric" (parent := "execution") (uses := "closure-origin-hosttrace, closure-origin-hostcalls") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape.numeric_path") (autoDeps := false)
The recorded host effects imply the four numeric calls under the resolved host environment.
:::

:::proof "closure-origin-hostnumeric" (uses := "closure-origin-hostunary, closure-origin-hostindicesused")
Apply unary import execution with the signature and position of each visited operation.
:::

:::theorem "closure-origin-hostagreement" (parent := "execution") (uses := "closure-origin-hostslots, closure-origin-hostcalls") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape.run_liveSlots_eq, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape.transfer_calls") (autoDeps := false)
Any host environment agreeing at the four visited positions preserves these calls.
:::

:::proof "closure-origin-hostagreement" (uses := "closure-origin-receivertape")
Each position lies inside the import prefix. Execution consults only the corresponding host function. This property concerns this path alone, while module validation checks every import.
:::

:::theorem "closure-origin-hostcallee" (parent := "execution") (uses := "closure-origin-receiverlayout, closure-origin-receivermodule") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape.callee_run, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape.callee_run_zero") (autoDeps := false)
With positive fuel the projection returns its second argument and preserves the stack suffix. At zero fuel its first local read cannot execute.
:::

:::proof "closure-origin-hostcallee" (uses := "closure-target-calleelaw")
Locate the first internal function immediately beyond the import table.
Use the {bpref "closure-target-calleelaw"}[projection rule] with the second selector.
:::

:::theorem "closure-origin-hostentry" (parent := "execution") (uses := "closure-origin-receiverlayout, closure-origin-receivermodule") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape.physical_findExport_main, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape.physical_run_main_return, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape.physical_run_main_outOfFuel") (autoDeps := false)
The entry export follows the projection. A body return pushes the result over the caller suffix, and exhaustion propagates unchanged.
:::

:::proof "closure-origin-hostentry"
Look up the export and function, initialize the two local slots and split the two input words from the untouched stack suffix.
:::

:::theorem "closure-origin-hostlow" (parent := "execution") (uses := "closure-origin-branchtape") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape.dispatch_outOfFuel") (autoDeps := false)
Below four units of fuel the caller runs out of fuel, given the import results and exhaustion of the projection at zero.
:::

:::proof "closure-origin-hostlow"
For fuel zero the first local read fails. At one and two the selected nested bodies lack fuel. At three the internal call reaches the projection with none left.
:::

:::theorem "closure-origin-hosttape" (parent := "execution") (uses := "closure-origin-receiverlayout, closure-origin-receivermodule") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape.entryTape_eq, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape.entryTape_run") (autoDeps := false)
With the required calls supplied, the physical entry body returns the second word for all fuel bounds of at least four.
:::

:::proof "closure-origin-hosttape" (uses := "closure-origin-receivertape, closure-origin-receiverarm")
Split the tape at the first candidate and substitute the indices for each binder layout into the dispatch calculation.
:::

:::theorem "closure-origin-hostfuel" (parent := "execution") (uses := "closure-origin-hostcalls, closure-origin-receiverlayout") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape.physical_run") (autoDeps := false)
The four numeric host calls determine the entire exported run, including the exact fuel cutoff and the remaining stack.
:::

:::proof "closure-origin-hostfuel" (uses := "closure-origin-hostcallee, closure-origin-hostentry, closure-origin-hostlow, closure-origin-hosttape")
Combine the two fuel cases with the projection result. Only the choice of branch and internal call depth matter for this bound.
:::

:::theorem "closure-origin-hostcompiled" (parent := "execution") (uses := "closure-origin-receiverstates, closure-origin-hostslots, closure-origin-receivermodule") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape.compiled_run") (autoDeps := false)
For either receiving parameter and either result binder, the compiled entry returns the second tag exactly from fuel four onward. The closure at the heap base has been released and the frontier has advanced by forty bytes.
:::

:::proof "closure-origin-hostcompiled" (uses := "named-entry-warmstart, named-entry-warmrun, closure-origin-receiverwords, closure-origin-word")
Start the checked module with a forty-byte reserve at the heap base.
Both immediate inputs are represented in the initial witness. The warm
run then gives the exact cutoff, released cell and caller suffix for
every host environment agreeing at the four visited slots. Recover
the second word from the returned lane.
:::

:::theorem "closure-origin-hostreturn" (parent := "execution") (uses := "closure-origin-receivers, closure-origin-receiverstates, closure-origin-rootargs") (tags := "program-instance, retire-after-return") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape.projection_returns") (autoDeps := false)
All four programs compile. For any two encodable tags the source returns at fuel eight or above and the Wasm export returns at the effective binder kind. Both machines consume the closure.
:::

:::proof "closure-origin-hostreturn" (uses := "closure-origin-receiveraccepted, closure-origin-receiverrun, closure-origin-hostcompiled")
Use the exact source fuel law. Select the generated host environment itself, take four as the Wasm threshold and retain the same final store, returned word and caller suffix at every greater fuel bound.
:::
