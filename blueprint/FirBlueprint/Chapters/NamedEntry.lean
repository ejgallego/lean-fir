import FirBlueprint.Targets.NamedPaid
import FirBlueprint.Targets.NamedOption
import FirBlueprint.Targets.ScheduledExport
import FirBlueprint.Targets.ScheduledWidth
import FirBlueprint.Targets.ScheduledBound
import FirBlueprint.Targets.ScheduledCapacity
import FirBlueprint.Targets.PreparedProjection
import FirBlueprint.Targets.EmbedExact
import FirBlueprint.Targets.EmbedEntry
import FirBlueprint.Targets.EmbedFresh
import FirBlueprint.Targets.EmbedCut
import FirBlueprint.Targets.EmbedProjection
import FirBlueprint.Targets.EmbedResult
import FirBlueprint.Targets.EmbedNoHeap
import FirBlueprint.Targets.EmbedRollback
import FirBlueprint.Targets.EmbedTrap
import FirBlueprint.Targets.EmbedSize
import FirBlueprint.Targets.WarmCapacity
import FirBlueprint.Targets.WarmAlias
import FirBlueprint.Targets.WarmExport
import FirBlueprint.Targets.InputCanonical
import FirBlueprint.Targets.InputEffect
import FirBlueprint.Targets.InputAllocation
import FirBlueprint.Targets.InputStable
import FirBlueprint.Targets.InputReadback
import FirBlueprint.Targets.InputPromotion
import FirBlueprint.Targets.NamedChecked
import FirBlueprint.Targets.NamedReceiver
import FirBlueprint.Targets.NamedMeter
import FirBlueprint.Targets.NamedTrace
import FirBlueprint.Targets.NamedNullary
import FirBlueprint.Targets.EffectfulNamedReturn
import FirBlueprint.Targets.RootedPaidExternalExamples
import Verso
import VersoManual
import VersoBlueprint
import FirBlueprint.Notation

open Verso.Genre Verso.Genre.Manual Informal

#doc (Manual) "From a named call to a Wasm export" =>
%%%
tag := "named-entry"
%%%

A client supplies a name and a list of arguments. The compiler simulation
starts one step later, inside a body with its parameters already bound.
When can we remove that step? For a positive-arity function called with
exactly its declared arguments, the two runs visit the same states after
entry. A nullary call can skip the body on a cache hit or arrange to
publish the result on return.

There is a second question at the other end of the run. The source
observation records the heap, world and trace. The return relation also
depends on the global table and the next free source location. We therefore
carry the actual terminal state through the proof. The
{bpref "compiler-named-entry-bridge"}[general bridge] also needs a reviewed
domain of permitted inputs and a body simulation on that domain.

# Positive arity and exact binding
%%%
tag := "named-binding"
%%%

:::theorem "named-entry-arity" (parent := "execution") (uses := "named_call_arity_split") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry.bindParams_size_eq, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry.bindParams_iff_size") (autoDeps := false)
Parameter binding succeeds exactly when the argument and parameter counts agree.
:::

:::proof "named-entry-arity"
The length check precedes the fold that extends the environment. A mismatch returns an error. At equal lengths the fold always returns an environment.
:::

:::theorem "named-entry-binding-domain" (parent := "execution") (uses := "source-runtime-model") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.lookup_bind_iff, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.lookup_bindParams_iff") (autoDeps := false)
After a successful parameter bind, a variable has a value exactly when
its name occurs in the parameter row. Even repeated names satisfy
this equivalence. Determining the value at an index needs more.
:::

:::proof "named-entry-binding-domain" (uses := "named-entry-arity")
A single binding adds its name to the domain. Fold over the zipped
parameters and arguments starting with the empty environment.
Their equal lengths ensure that the zip includes every parameter.
:::

:::theorem "named-entry-arguments" (parent := "execution") (uses := "named-entry-arity, source-runtime-model") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry.distinct_parameter_ids, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry.lookup_bindParams_getElem, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry.bindParams_args_injective") (autoDeps := false)
Bind arguments to a parameter list with distinct identifiers. Each
identifier recovers the value at its own index. Two argument arrays
bound to the same environment therefore coincide.
:::

:::proof "named-entry-arguments" (uses := "named-entry-arity")
Later bindings preserve the lookup of every earlier parameter.
Read the arrays at each identifier and use their common length.
:::

:::theorem "named-entry-first" (parent := "execution") (uses := "core_step_function, named-source-entry, named_call_arity_split") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry.coreStep_initialState_code_iff") (autoDeps := false)
A named invocation enters a code body with the original runtime, an empty continuation and an empty join environment exactly when lookup selects that code, the declaration has positive arity and its parameters bind to the displayed environment.
:::

:::proof "named-entry-first" (uses := "closure-origin-saturation, named-entry-arity")
A short call yields a closure. Excess arguments leave an apply frame. With no arguments a cache hit yields the cached value, and a cold nullary call leaves a cache frame. Successful binding at positive arity rules out all of these cases.
:::

:::theorem "named-entry-step" (parent := "execution") (uses := "executable_step_function, source-fuel-runner, finite_machine_steps") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry.executeStep_of_coreStep_next, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry.execSteps_succ_iff, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry.execEvaluates_iff, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry.run_succ_eq") (autoDeps := false)
After a deterministic advance, the remaining executable path reaches the same state in one fewer step. This also transfers finite evaluation and the fuelled run, including its residual state on exhaustion.
:::

:::proof "named-entry-step"
The first transition of any nonempty path agrees with the given one. A terminal observation at the starting state would contradict that advance. Unfold the runner once for the fuel equation.
:::

:::theorem "named-entry-saturated" (parent := "execution") (uses := "named-source-entry, executable_step_function") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry.executeStep_initialState_saturated") (autoDeps := false)
A successful binding for a positive-arity code declaration puts the
machine in its body in one executable step, for every initial runtime
and external implementation.
:::

:::proof "named-entry-saturated" (uses := "named-entry-first, named-entry-step")
The binding and positive arity select the direct entry case.
This internal step makes no external request.
:::

:::theorem "named-entry-relational" (parent := "execution") (uses := "core_step_graph_relation, finite_machine_steps, unbounded_finite_execution") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry.steps_succ_iff, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry.steps_done_iff, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry.diverges_iff") (autoDeps := false)
An internal step also transfers finite paths, terminal observations and divergence under any relational external specification.
:::

:::proof "named-entry-relational"
At this position a request step would contradict the internal result. Remove or prepend the unique step. For divergence, shift the required length of each finite prefix by one.
:::


# Fuel, allocation and external events
%%%
tag := "named-cost"
%%%

:::theorem "named-entry-meter" (parent := "execution") (uses := "source-meter, source-charged-steps") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry.measure_succ_of_zero_step, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry.chargedSteps_succ_iff_of_zero_step, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry.chargedSteps_succ_iff_of_exact_meter") (autoDeps := false)
An advance charged exactly zero leaves the total byte count unchanged. The executable meter at one more unit of fuel agrees with the continuation even when measurement fails.
:::

:::proof "named-entry-meter"
Split the first charge from the remainder. For the relational converse, prepend the same advance and its zero charge. An exact meter supplies both existence and uniqueness of that charge.
:::

:::theorem "named-entry-cost" (parent := "execution") (uses := "unified-program-meter, named-source-entry") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry.localCharge?_initialState, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry.measure_localCharge?_saturated_succ, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry.chargedSteps_localCharge_saturated_succ_iff") (autoDeps := false)
For exact positive entry the local meter spends one unit of interpreter fuel and zero allocation bytes before starting the body. The charged path retains the terminal state and total byte count.
:::

:::proof "named-entry-cost" (uses := "named-entry-meter, named-entry-saturated")
The invocation control has zero local charge. The binding selects the body transition, so the zero-charge rule applies with the original runtime.
:::

:::theorem "named-entry-terminal" (parent := "execution") (uses := "executable_step_function, finite_machine_steps, return_and_unreachable") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry.execSteps_terminal_unique, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry.executeStep_done_returned") (autoDeps := false)
Two terminating executable paths from the same state with the same external implementation agree on length, last state and observation. A successful return has yielded control and no remaining frames.
:::

:::proof "named-entry-terminal" (uses := "source-run-prefix, source-run-resume")
Stop at each path's last state. Each count is below the other path's
completion threshold, so the counts agree. There are zero advances
left between the two states. Inspect the final control to identify
the returned value and the observation.
:::

:::theorem "named-entry-fuel" (parent := "execution") (uses := "source-fuel-runner, executable_step_function") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry.run_done_unique_terminal, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry.run_done_returned_unique_terminal") (autoDeps := false)
A completed run determines a unique terminal state. If it took $`n` advances, the least fuel reporting its observation is $`n+1`. The last unit inspects the terminal control.
:::

:::proof "named-entry-fuel" (uses := "named-entry-terminal, source-run-fuel-threshold")
Extract a path from the completed run and apply the exact fuel bound. Compare every other terminating path to that one before projecting the runtime to an observation.
:::

:::theorem "named-entry-event" (parent := "execution") (uses := "executable_step_function, external_request_protocol, external_resumption, source-runtime-model") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry.coreStep_next_preserves_world_trace, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry.externalStep_appends_one_event, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry.executeStep_next_trace_step, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry.executeStep_done_preserves_world_trace") (autoDeps := false)
An internal advance preserves the world and trace. Resuming a successful external request appends its name, arguments and actual result as one event and takes the world from the response. A terminal step reports the current world and trace.
:::

:::proof "named-entry-event" (uses := "unified-reuse-closure-shared-count")
Follow each heap operation through the core transition. The allocation and reference-count operations leave both fields unchanged, including recursive release. A closure take changes only the heap. Only resumption constructs an event.
:::

:::theorem "named-entry-trace" (parent := "execution") (uses := "finite_machine_steps, source-fuel-runner, source-runtime-model") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry.execSteps_trace_decomposition, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry.execEvaluates_trace_decomposition, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry.run_done_trace_decomposition") (autoDeps := false)
The initial trace is a prefix of every reachable trace. Each new event costs one advance, so a run finishing with fuel $`f` has fewer than $`f` new events. An empty suffix forces the initial and final worlds to agree.
:::

:::proof "named-entry-trace" (uses := "named-entry-event")
Concatenate the suffixes in execution order and count internal advances separately. An empty suffix excludes every successful external transition. No ordering assumption on world tokens is needed.
:::


# A generated entry at a related store
%%%
tag := "named-store"
%%%

:::theorem "named-entry-generated" (parent := "execution") (uses := "supported-export-package, closure-flow-check") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry.named_generated_export") (autoDeps := false)
For a closure-flow-safe program accepted by the unified compiler, a named code declaration with a classified single result selects a generated row and a supported export. Both have the same function and effective result kind. The physical index adds the import count to the symbolic index.
:::

:::proof "named-entry-generated" (uses := "unified-compilation-equations, closure-origin-canonical")
Use the equations for the checked outputs. The canonical export
proof selects the row and returns the name from lookup. It needs
the whole-program flow check to fill the supported function's
program support field.
:::

:::theorem "named-entry-actuals" (parent := "execution") (uses := "concrete-state-relation") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry.arity, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry.entryEnv") (autoDeps := false)
Suppose the generated row has known parameter kinds and the reversed stack inputs represent the source arguments at those kinds. Both arities agree with the declaration. Binding determines a unique environment related to the initial target locals.
:::

:::proof "named-entry-actuals" (uses := "named-entry-arity")
Count the semantic and physical sides of the argument relation. Equal
lengths give a binding. The generated parameter list identifies the
local slots in declaration order.
:::

:::theorem "named-entry-layout" (parent := "execution") (uses := "concrete-state-relation") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry.localLayout, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry.localFrameAligned") (autoDeps := false)
The generated frame has exactly the declared parameter and local counts and agrees with the length of the binding list.
:::

:::proof "named-entry-layout" (uses := "named-entry-actuals")
The adapter preserves the function signature. Reversing the operand prefix preserves its length, so initializing the local vector fills exactly the parameter segment.
:::

:::theorem "named-entry-frame" (parent := "execution") (uses := "entry-frame-bundle, concrete-runtime-relation") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry.entryFrame") (autoDeps := false)
The generated row gives the entry frame with no reuse facts at any related store with clear failure state, aligned closure tables and allocation ABI, related lazy globals, and the specified space reserve. The installed integer, natural and scalar operations must meet their result laws.
:::

:::proof "named-entry-frame" (uses := "named-entry-actuals, named-entry-layout")
Combine the environment relation with the runtime relation. Empty reuse facts carry no ownership obligations. Use the generated layout for local alignment and the descriptor table for closure ownership.
:::

:::theorem "named-entry-enter" (parent := "execution") (uses := "supported-export-package, named-source-entry") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry.enter_export") (autoDeps := false)
An export selecting the named positive-arity declaration enters the exact code state used by its body proof whenever binding succeeds.
:::

:::proof "named-entry-enter" (uses := "named-entry-first")
The export supplies lookup, code and context identity. Substitute these into the first-step characterization.
:::

:::theorem "named-entry-row" (parent := "execution") (uses := "generated-declaration-row, named-source-entry, entry-frame-bundle, concrete-runtime-relation") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry.row_entry") (autoDeps := false)
Take a generated row for a positive-arity named declaration with
known parameter kinds. At any related store satisfying the frame's
cache, ownership, primitive and space requirements, represented
arguments determine the source environment, the first transition,
the target arity and the initial frame. The environment determines
the arguments. The body can still require closure evidence to run.
:::

:::proof "named-entry-row" (uses := "named-entry-arity, named-entry-actuals, named-entry-arguments, named-entry-first, named-entry-frame")
The parameter count gives a binding. The row certifies distinct
identifiers, so that binding recovers its arguments. The same row
supplies the selected code for the first step and the local layout
for the physical frame.
:::

:::theorem "named-entry-checked" (parent := "execution") (uses := "lcnf-entry-condition, supported-export-package, closure-flow-check, concrete-runtime-relation") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry.checked_entry") (autoDeps := false)
For a checked program with safe closure flow, select a supported
export for a positive-arity declaration with known parameter and
result kinds. Each represented invocation satisfying the store,
primitive and space conditions gives the production entry condition
and the exact first step. Its environment determines the inputs.
:::

:::proof "named-entry-checked" (uses := "named-entry-generated, named-entry-row")
Use the generated row that accompanies the supported export.
Their target functions agree, so the initial frame for that row
is the one required by the export.
:::


# Returning to the caller
%%%
tag := "named-return"
%%%

:::theorem "named-entry-stack" (parent := "execution") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry.internalRun_append_callerTail") (autoDeps := false)
For an internal Wasm function given exactly its parameter prefix, any successful run survives appending an arbitrary caller suffix. Fuel and final store stay fixed and the suffix follows the returned words.
:::

:::proof "named-entry-stack"
The interpreter splits the stack at the parameter count. Only the prefix initializes the locals. Inspect the successful exits, including the tail-call case where the machine truncates the results before restoring the suffix.
:::

:::theorem "named-entry-suffix" (parent := "execution") (uses := "return-post, supported-export-package, concrete-export-termination") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry.export_append_callerTail, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry.refinedReturnPost_append_tail, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry.exportCallerSuffixTransport_at") (autoDeps := false)
An internal export preserves any property of the final store when the caller suffix is restored beneath its results. In particular, a successful supported export with the correct parameter count and an empty caller suffix satisfies the corresponding return postcondition for every suffix.
:::

:::proof "named-entry-suffix" (uses := "named-entry-stack")
Export lookup fixes the internal function index. At every sufficient fuel apply the stack result and keep the same refinement witness and physical return word.
:::

:::theorem "named-body-evidence" (parent := "execution") (uses := "named-source-entry, finite_machine_steps, source-handler-inclusion, return-post, concrete-export-termination, supported-export-package") (lean := "FirBlueprint.Targets.ExternalReplay.Included.steps, FirBlueprint.Targets.ExternalReplay.Included.refl, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry.namedReturn_of_entryTrace, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry.namedReturn_of_entryTrace_plain, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry.namedReturn_of_bodyTrace, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry.supportedExport_namedReturn_of_bodyTrace") (autoDeps := false)
Suppose entry takes one step into a body that returns after $`n` advances.
The named execution reaches the same unframed yield after $`n+1` advances
and observes it at fuel $`n+2`. Given the matching internal export proof
with an empty caller suffix at that terminal runtime, the export returns
above every caller suffix. Any proved property of its final store survives.
:::

:::proof "named-body-evidence" (uses := "named-entry-terminal, source-run-fuel-threshold, source-handler-replay, named-entry-suffix")
Replay the body trace across handler inclusion, prepend the entry advance, extract the yielded control and empty frames from the terminal step, and apply the exact fuel threshold. Restore any caller suffix through the internal-export stack lemma while carrying the store predicate unchanged.
:::

:::theorem "named-entry-transport" (parent := "execution") (uses := "named-source-entry, return-post, concrete-export-termination, supported-export-package") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry.transport_of_bodyTrace, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry.transport_withStore, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry.transport") (autoDeps := false)
Fix a positive-arity named call with a successful parameter binding and
the correct target parameter count. One returning body trace and its
empty-suffix export proof suffice to establish the return for every caller
suffix. Alternatively, start with a successful named source run and a
proof for every matching returning body path. Both forms preserve the
extra store predicate and give the same least fuel $`n+2` for $`n` body
advances.
:::

:::proof "named-entry-transport" (uses := "named-entry-enter, named-entry-step, named-entry-fuel, named-body-evidence")
For a concrete body trace, prepend the entry advance and apply the shared trace-transport lemma directly. For the observation-driven form, remove the entry advance from the run, recover the unique body path and apply the same trace lemma at that path. The fuel pays for entry, the body advances and the last inspection.
:::

:::theorem "named-entry-root" (parent := "execution") (uses := "lcnf-entry-condition, admission-interface, address-space, return-post, concrete-export-termination") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry.terminatesWith_of_rootedExecSteps_tail") (autoDeps := false)
Under the uniform current-step admission and address-space hypotheses, a generated root with aligned cache names and a valid entry frame transports a returning body path at its exact last runtime.
:::

:::proof "named-entry-root" (uses := "rooted-terminal-extraction")
Construct the rooted relation at the generated function entry. The parameter prefix initializes the locals independently of the caller suffix. Apply the rooted execution theorem to this path and use the selected export index.
:::

:::theorem "named-entry-uniform" (parent := "execution") (uses := "admission-interface, address-space, lcnf-entry-condition, return-post, named-source-entry") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry.transport_rooted") (autoDeps := false)
The existing current-step laws suffice for the named result when the selected declaration, binding and initial frame match the call and its cache context.
:::

:::proof "named-entry-uniform" (uses := "named-entry-transport, named-entry-root")
Specialize the rooted theorem to the empty suffix to discharge the body premise. Transport the resulting postcondition along the named call.
:::


# What one invocation can pay for
%%%
tag := "named-paid"
%%%

A useful test for the named bridge is a call that allocates. The source
observation alone forgets the allocation frontier. We can keep the
machine state from the body derivation and use it twice, once to fix the
fuel threshold and once to state what the target store represents.

:::theorem "named-paid-body" (parent := "execution") (uses := "pure-paid-body, pure-cursor-syntax, lcnf-entry-condition, source-handler-inclusion, named-source-entry, return-post") (lean := "FirBlueprint.Targets.Rooted.PaidBody.named_at, FirBlueprint.Targets.Rooted.PaidBody.named") (autoDeps := false)
Suppose the named call takes one step into a priced body. A paid derivation
of `n` body advances with a charge of `c` bytes, covered by the prepared
entry, determines the full terminal runtime at any supported export label.
A source interpreter that agrees on the successful requests returns exactly
at fuel `n + 2` and above. For every caller suffix the Wasm export terminates
with the related value above that suffix and advances its heap cursor by `c`.
:::

:::proof "named-paid-body" (uses := "pure-paid-export, named-body-evidence")
Extract the concrete body trace and empty-suffix priced export from the paid
derivation, then apply the shared body-trace transport through the handler
inclusion and entry transition.
:::

:::theorem "named-option-pair" (parent := "execution") (uses := "core-fragment-option-pair-preservation, named-source-entry, finite_machine_steps, return-post") (tags := "program-instance, retire-after-return") (lean := "FirBlueprint.Targets.CoreFragment.CoreExecutionBudget.entryTerminal, FirBlueprint.Targets.CoreFragment.Examples.optionPairNamed") (autoDeps := false)
For both option inputs the case split and helper call yield the pair
in the actual terminal runtime. The number of body advances determines
the least named fuel, and the export preserves every caller suffix.
This example uses the Core execution budget. Its case split and internal
call are outside the current paid body constructors.
:::

:::proof "named-option-pair" (uses := "core-fragment-universal-preservation, named-body-evidence")
Use the same charged source derivation for the terminal state and the
universal Core theorem. Recover the internal function and parameter
count from the lowering and adaptation layout, then apply the shared
entry-trace transport without replaying the Wasm instructions.
:::

# A return outside uniform admission
%%%
tag := "named-example"
%%%

:::theorem "named-entry-receiver" (parent := "execution") (uses := "closure-origin-receiverstates, source-fuel-runner") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry.objectBoundary_named_terminal_unique, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry.objectBoundary_named_terminal, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry.objectBoundary_entryBody_steps, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry.objectBoundary_entryBody_terminal_unique") (autoDeps := false)
For all four receiver annotations the named execution takes seven advances and the body takes six. Every terminating path reaches the same consumed runtime with next location one, no globals and the second tag as result.
:::

:::proof "named-entry-receiver" (uses := "named-entry-terminal, closure-origin-receiverrun, closure-origin-receiverentry, closure-origin-receiverenter, closure-origin-receiveryield")
Follow the capture, dispatch, entry and return steps. Compare each terminal path with this explicit path using executable determinism.
:::

:::theorem "named-entry-example" (parent := "execution") (uses := "closure-origin-receiverstates, lcnf-entry-condition, concrete-export-termination, admission-interface, return-post") (tags := "program-instance, retain-control") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry.receiver_bridge") (autoDeps := false)
All four receiver annotations admit a real instance of the transport theorem for every pair of encodable tags with rejecting externals. The generated entry satisfies the forty-byte reserve. Uniform current-step admission fails for this program, yet the export returns at the actual terminal runtime for every caller suffix.
:::

:::proof "named-entry-example" (uses := "named-entry-transport, named-entry-receiver, closure-origin-receiverroot, closure-origin-receiverfunded, closure-origin-receiverslots, closure-origin-hostcompiled, closure-origin-receiveryield")
Feed the six-step body trace, its terminal yield, and the empty-suffix compiled run directly into the body-trace transport theorem, using the generated row for its result ABI. The bridge prepends the entry step to produce the seventh advance and restores every caller suffix without recovering a fuelled named run or invoking terminal uniqueness. The earlier capture gives the independent admission obstruction.
:::


# Why nullary entry is different
%%%
tag := "named-cache"
%%%

:::theorem "named-entry-hit" (parent := "execution") (uses := "nullary_cache_semantics, named-source-entry, source-fuel-runner") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry.nullary_cacheHit_run") (autoDeps := false)
A nullary cache hit returns the stored value with exactly two units of fuel as the minimum. The declaration need not be inspected.
:::

:::proof "named-entry-hit" (uses := "source-run-fuel-threshold")
One advance yields the cached value and one inspection reports it. The terminal path gives both the successful and exhausted fuel ranges.
:::

:::theorem "named-entry-miss" (parent := "execution") (uses := "nullary_cache_semantics, named-source-entry, source-fuel-runner") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry.nullary_cacheMiss_enter, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry.nullary_cacheMiss_publish_run") (autoDeps := false)
A cold nullary code entry runs with a single publication frame. If $`k` body advances reach a yield with just that frame, the named call needs $`k+3` fuel to return and stores the value under the entry name.
:::

:::proof "named-entry-miss" (uses := "source-run-fuel-threshold")
Bind the empty parameter list and follow the given body path. One advance publishes the result and empties the continuation. Count entry and the terminal inspection as well.
:::

:::theorem "named-entry-domain" (parent := "execution") (uses := "concrete-export-termination, return-post, concrete-runtime-relation") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry.cache_domain") (autoDeps := false)
Any two return refinements of the same export invocation agree on which global names are initialized. The witnesses and the claimed return kinds may differ.
:::

:::proof "named-entry-domain"
Run the fixed export at a fuel bound sufficient for both claims. A binding in either source runtime forces an initialized concrete slot in the common final store, which forces a binding in the other runtime.
:::

:::theorem "named-entry-publication" (parent := "execution") (uses := "concrete-export-termination, return-post, nullary_cache_semantics") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry.publication_boundary") (autoDeps := false)
If the slot is absent at body exit, the same export invocation cannot also satisfy the postcondition for the published runtime. This holds even when marking the value persistent leaves the heap unchanged and both observations agree.
:::

:::proof "named-entry-publication" (uses := "named-entry-domain, unified-cache-observation")
Publication initializes the slot. The two final cache domains would disagree, contradicting the common invocation. The heap criterion explains exactly when the two projected observations coincide.
:::

# Recovering arguments from generated locals
%%%
tag := "argument-readback"
%%%

:::theorem "named-entry-classify" (parent := "execution") (uses := "abi-kinds-and-carriers") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry.declarationParameterKinds_of_checked") (autoDeps := false)
After a successful checked compilation, every declaration found by
name has one ABI kind per parameter.
:::

:::proof "named-entry-classify" (uses := "unified-compilation-equations, closure-origin-declaration-check, declaration-parameter-kinds")
Extract the lowering equation and the selected declaration's
support check. Classify its parameters directly.
:::

:::theorem "named-entry-result" (parent := "execution") (uses := "abi-kinds-and-carriers") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry.abiKind?_of_effectiveResult_some, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry.effectiveResult_ne_none_iff_abiKind?_some, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry.effectiveResult_eq_none_iff_void_of_checked, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry.declarationResult_dichotomy_of_checked") (autoDeps := false)
For a declaration found by name after successful checked compilation,
either the declared result is void and the effective result is absent,
or the effective kind refines the single declared result.
:::

:::proof "named-entry-result" (uses := "unified-compilation-equations, closure-origin-declaration-check, closure-origin-result-kind")
Use the selected declaration's support check to exclude a
classification error. The result refinement theorem relates each
effective kind to its declared result.
:::

:::theorem "named-entry-bindings" (parent := "execution") (uses := "generated-declaration-row, semantic-binding-at-abi, semantic-value-at-abi") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry.lookup_bindParams_of_parameterIdsUnique, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry.semanticValuesAtAbi_iff_paramBindings") (autoDeps := false)
Source arguments meet the parameter ABI row exactly when each generated parameter binding has the corresponding semantic type in the bound environment.
:::

:::proof "named-entry-bindings" (uses := "named-entry-arguments")
The row records distinct parameter identifiers. Recover each lookup by position. The generated list pairs those identifiers and kinds in the same order, so the implication in the binding judgment has a witness at every parameter.
:::

:::theorem "named-entry-inverse" (parent := "execution") (uses := "generated-declaration-row, concrete-state-relation, physical-value-relation") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry.constructorArgumentsRelated_of_entryEnvLocalsRelated, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry.entryEnvLocalsRelated_iff_constructorArgumentsRelated") (autoDeps := false)
Fix a successful binding and the correct operand count. The local relation at the generated entry holds exactly when the reversed input stack represents the source arguments at the parameter kinds.
:::

:::proof "named-entry-inverse" (uses := "named-entry-bindings, named-entry-arity")
For the reverse direction, locate each distinct identifier in the parameter prefix, ahead of any other locals. Read its argument from the environment and its physical value from that exact slot. The generated row supplies the forward implication.
:::

:::theorem "named-entry-retype" (parent := "execution") (uses := "physical-value-relation, refinement-witness, semantic-value-at-abi") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry.inputs_witnessExtension, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry.inputs_reclassify_of_extends, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry.inputs_reclassify_iff_of_extends") (autoDeps := false)
A represented input row remains represented when the witness extends. Under that extension, the same words represent the same arguments at a new ABI row exactly when the arguments satisfy its semantic typing.
:::

:::proof "named-entry-retype" (uses := "closure-origin-related-inputs")
Transport every physical representation along the extension. For each new kind, apply semantic reclassification to the existing lane. In the converse direction forget the physical representation.
:::

:::theorem "named-entry-precise" (parent := "execution") (uses := "physical-value-relation, semantic-value-at-abi") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry.physicalValueRel_tobject_to_object_iff_of_extends, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry.physicalValueRel_tobject_to_tagged_iff_of_extends, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry.inputs_tobject_to_object_iff_of_extends, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry.inputs_tobject_to_tagged_iff_of_extends") (autoDeps := false)
A general object argument can be read at a precise heap kind exactly when the source reference is a heap location. The corresponding criterion for the tagged kind is a tagged source value. This applies within a longer argument row.
:::

:::proof "named-entry-precise" (uses := "named-entry-retype, closure-origin-related-inputs")
Split the row at that argument and specialize semantic reclassification. The neighboring elements retain their existing types.
:::


# Which direction is unique?
%%%
tag := "argument-uniqueness"
%%%

:::theorem "named-entry-readback" (parent := "execution") (uses := "physical-value-relation, refinement-witness") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry.physicalValueRel_semantic_unique, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry.constructorArgumentsRelated_semantic_unique, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry.constructorArgumentsRelated_array_unique") (autoDeps := false)
At a fixed ABI and well-formed witness, a physical value determines its semantic value. The same holds for a complete operand row.
:::

:::proof "named-entry-readback"
Decode the physical lane. Distinguish immediates, heap addresses and zero sentinels. Injectivity of the location map and disjointness of heap objects and promoted tags rule out ambiguous addresses. Compare rows element by element.
:::

:::theorem "named-entry-promotion" (parent := "execution") (uses := "physical-value-relation, concrete-heap-relation, refinement-witness") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry.encodeTagged_nonunique_physical_representations, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry.encodeTagged_nonunique_physical_representations_initial, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry.physicalValueRel_not_unique_for_promoted_tag") (autoDeps := false)
The converse fails even in a reachable heap. For any tag above the immediate range and enough space for two promotions, two successive encodings give distinct words for that tag at one well-formed final witness. Both words work at the tagged and general object kinds.
:::

:::proof "named-entry-promotion" (uses := "closure-origin-word")
The allocator advances by one aligned promoted payload on each call. Transport the first representation through the second allocation and use the fresh address for the other. The empty initial heap supplies a concrete instance.
:::

:::theorem "named-entry-locations" (parent := "execution") (uses := "physical-value-relation, concrete-heap-relation, concrete-runtime-relation") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry.physicalValueRel_heap_iff, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry.not_physicalValueRel_tagged_heap, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry.liveHeapRel_heap_representable_of_findCell, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry.concreteRuntimeRel_live_heap_representable, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry.not_physicalValueRel_heap_iff_lookup_none, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry.liveHeapRel_lookup_none_iff_findCell_none, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry.liveHeapRel_unrepresentable_heap_iff_findCell_none, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry.concreteRuntimeRel_unrepresentable_heap_iff_findCell_none") (autoDeps := false)
In related heaps, the witness maps a source location exactly when the heap contains a cell there. The mapping supplies a physical representation at both object kinds. With a live cell it also supplies the live payload invariant.
:::

:::proof "named-entry-locations"
Invert the object representation to recover the address lookup. The two directions of heap refinement connect that lookup to the cell. Liveness selects the live alternative of the cell relation.
:::

:::theorem "named-entry-dead" (parent := "execution") (uses := "physical-value-relation, concrete-runtime-relation") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry.liveHeapRel_dead_heap_still_mapped_and_representable, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry.concreteRuntimeRel_dead_heap_still_mapped_and_representable, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry.concreteRuntimeRel_heap_representable_not_implies_live") (autoDeps := false)
A representable heap reference can point to a dead cell. Neither a precise object ABI nor the general object ABI guarantees liveness.
:::

:::proof "named-entry-dead" (uses := "named-entry-locations")
Box a machine-sized zero in the initial heap, then delete the box. The runtime relation still records its location and the freed header. The mapped address represents the same reference even though the source cell is dead.
:::


# Computing the operand prefix
%%%
tag := "argument-encoding"
%%%

:::definition "named-entry-refpicker" (parent := "execution") (uses := "refinement-witness") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry.encodeRef?") (autoDeps := false)
For a heap location, use the location map. For a tagged value that fits, use the immediate word. Otherwise select the first matching promotion. A missing entry causes failure.
:::

:::theorem "named-entry-refpick" (parent := "execution") (uses := "named-entry-refpicker, concrete-value-relation") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry.encodeRef?_heap, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry.encodeRef?_tagged_immediate, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry.encodeRef?_sound, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry.encodeRef?_exists_iff") (autoDeps := false)
The reference encoder succeeds exactly when some word represents the source reference at this witness. Every word it selects is related.
:::

:::proof "named-entry-refpick"
A location has a direct lookup. For tags above the immediate bound, a search succeeds exactly when the promotion list contains a matching payload.
:::

:::definition "named-entry-basic" (parent := "execution") (uses := "abi-kinds-and-carriers, source-value-forms") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry.basicLane?") (autoDeps := false)
Encode scalar values, erased values and empty reuse tokens without consulting a witness. Floating values retain their raw bits. Machine-sized integers occupy a full 64-bit lane.
:::

:::theorem "named-entry-basiclaw" (parent := "execution") (uses := "named-entry-basic, concrete-value-relation, semantic-value-at-abi") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry.basicLane?_object, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry.basicLane?_reuseSome, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry.basicLane?_sound, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry.basicLane?_of_valueRel, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry.basicLane?_eq_some_iff, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry.basicLane?_unique_of_valueRel, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry.exists_basicLane?_of_semanticValueAtAbi") (autoDeps := false)
The basic encoder is exact for these shapes at every witness. It leaves object references and nonempty reuse tokens to the witness-dependent encoder.
:::

:::proof "named-entry-basiclaw"
Inspect the ABI and the value constructor. For a narrow integer, the equality of unsigned values determines the entire word. For floating values the lane stores the given bits directly.
:::

:::definition "named-entry-stackencoder" (parent := "execution") (uses := "abi-kinds-and-carriers") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry.encodeStack?") (autoDeps := false)
Process parameter kinds and source arguments together. Push each encoded word onto the front of the accumulated stack, rejecting mismatched lengths or failed elements.
:::

:::theorem "named-entry-stacklaw" (parent := "execution") (uses := "named-entry-stackencoder, physical-value-relation") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry.encodeStack?_sound, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry.encodeStack?_exists_iff") (autoDeps := false)
If the element encoder is sound and succeeds whenever some representation exists, the stack encoder satisfies the same two properties for complete rows in Wasm order.
:::

:::proof "named-entry-stacklaw"
An arbitrary starting accumulator is a suffix of the final result. Use that identity to isolate the first operand and apply induction to the tail.
:::

:::definition "named-entry-encoder" (parent := "execution") (uses := "named-entry-refpicker, named-entry-basic") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry.encodeInput?") (autoDeps := false)
Choose a word from the given witness for object references and nonempty reuse tokens. Encode the remaining shapes directly. This function performs no allocation.
:::

:::theorem "named-entry-encoded" (parent := "execution") (uses := "named-entry-encoder, named-entry-stackencoder, physical-value-relation") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry.encodeInput?_sound, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry.encodeInput?_exists_iff, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry.inputs_exist_iff") (autoDeps := false)
The encoder succeeds precisely on representable arguments. Applying it to a whole row constructs a related operand prefix whenever one exists.
:::

:::proof "named-entry-encoded" (uses := "named-entry-refpick, named-entry-basiclaw, named-entry-stacklaw")
Use the location or tag relation for the reference cases and the basic lane relation elsewhere. Apply the stack theorem to these pointwise results.
:::


# Exactly what entry requires
%%%
tag := "argument-conditions"
%%%

:::theorem "named-entry-required" (parent := "execution") (uses := "lcnf-entry-condition, entry-frame-bundle, concrete-runtime-relation") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry.lcnfEntry_necessity, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry.lcnfEntry_reserve_mono") (autoDeps := false)
Every production entry supplies the operand count, local and runtime relations, clear failure state, closure and cache alignment, primitive laws and the current reserve. The entry also works for a smaller reserve.
:::

:::proof "named-entry-required"
Project the nested frame and use context identity for the closure ABI. Weakening the reserve leaves all other fields intact.
:::

:::theorem "named-entry-equivalence" (parent := "execution") (uses := "lcnf-entry-condition, generated-declaration-row, physical-value-relation") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry.entry_iff") (autoDeps := false)
For a bound call on the generated function with no reuse facts, the production entry condition is equivalent to represented arguments, the stated current-store and cache conditions, the three primitive laws and the requested byte reserve.
:::

:::proof "named-entry-equivalence" (uses := "named-entry-frame, named-entry-inverse, named-entry-required")
Recover the operand relation from the generated local layout for necessity. Conversely, build the production frame from the same row and transfer its function identity to the export.
:::

:::theorem "named-entry-choice" (parent := "execution") (uses := "lcnf-entry-condition, named-entry-encoder, named-entry-stackencoder") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry.encode_entry_iff") (autoDeps := false)
If any input stack satisfies this bound entry condition, the stack chosen by the executable encoder also satisfies it. This concerns entry alone. Two different encodings need not have identical execution traces.
:::

:::proof "named-entry-choice" (uses := "named-entry-equivalence, named-entry-encoded")
The current store, witness, reserve and implementation laws are unchanged. Replace the operand relation by the one computed for the same arguments.
:::


# Preparing a fresh invocation
%%%
tag := "argument-fresh"
%%%

:::definition "named-entry-fresh" (parent := "execution") (uses := "source-value-forms") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry.FreshEncodable") (autoDeps := false)
A fresh argument contains no heap location or nonempty reuse token. A tagged payload must fit the immediate range. The ABI still determines which scalar or sentinel shapes are allowed.
:::

:::theorem "named-entry-freshunique" (parent := "execution") (uses := "named-entry-fresh, physical-value-relation, semantic-value-at-abi") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry.physicalValueRel_initialWitness_exists_iff, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry.physicalValueRel_initialWitness_unique, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry.constructorArgumentsRelated_initialWitness_exists_iff, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry.constructorArgumentsRelated_initialWitness_unique") (autoDeps := false)
In the initial witness a source argument has a physical representation exactly when it is fresh and has the requested semantic ABI. That representation is unique. The result extends to lists.
:::

:::proof "named-entry-freshunique"
There are no heap or promoted entries. A tagged payload must therefore be immediate. In the remaining cases the scalar bits or the sentinel determine the word. Apply the argument along the row.
:::

:::theorem "named-entry-install" (parent := "execution") (uses := "lcnf-entry-condition, generated-declaration-row") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry.fresh_entry") (autoDeps := false)
At an initial store the frame follows from the generated function, binding, represented arguments, a fitting reserve and the installed primitive laws. The cache may have declared slots.
:::

:::proof "named-entry-install" (uses := "named-entry-frame, unified-reuse-closure-pap-initial")
Successful adaptation gives symbolic validation. The validator supplies cache uniqueness and signatures, and the adapter initializes the slots. The initial runtime provides the empty heap relation, closure tables and allocation alignment.
:::

:::definition "named-entry-freshinputs" (parent := "execution") (uses := "named-entry-encoder, named-entry-stackencoder") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry.freshInputs?") (autoDeps := false)
Compute the parameter kinds from the source program and declaration, then encode the source arguments against empty location and promotion tables. The result is the operand prefix to pass to Wasm.
:::

:::theorem "named-entry-freshdomain" (parent := "execution") (uses := "named-entry-freshinputs, named-entry-fresh, semantic-value-at-abi") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry.freshInputs?_iff, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry.freshInputs?_domain") (autoDeps := false)
For known parameter kinds, the fresh input algorithm succeeds exactly for correctly typed fresh arguments. Every related operand prefix is the one it computes, regardless of the initial closure tables.
:::

:::proof "named-entry-freshdomain" (uses := "named-entry-encoded, named-entry-freshunique")
Changing the immutable dispatch and descriptor tables does not affect word selection. The initial witness has a unique representation, so existence of a related prefix fixes the computed stack.
:::

:::theorem "named-entry-prepare" (parent := "execution") (uses := "named-entry-freshinputs, supported-export-package, lcnf-entry-condition, named-source-entry") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry.checked_fresh_iff") (autoDeps := false)
Consider a checked compilation with safe closure flow and a selected positive-arity code declaration with a result. There is a generated export for which binding, the exact source step and the production entry frame hold together precisely when the stack equals the computed prefix, the requested reserve fits and the installed integer, natural and scalar operations meet their laws.
:::

:::proof "named-entry-prepare" (uses := "named-entry-generated, named-entry-classify, named-entry-result, named-entry-freshdomain, named-entry-equivalence, named-entry-actuals, named-entry-install, named-entry-enter")
Recover both classifications from the declaration and build the canonical export. Necessity follows by inverting the frame and using uniqueness in the initial store. Sufficiency uses the computed words to bind the arguments, install the frame and enter the body.
:::


# Counting external responses
%%%
tag := "argument-events"
%%%

:::definition "named-entry-internal" (parent := "execution") (uses := "core_step_function") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry.CoreSteps") (autoDeps := false)
An internal path contains only core advances. It uses no external implementation to supply a response.
:::

:::theorem "named-entry-silent" (parent := "execution") (uses := "named-entry-internal, finite_machine_steps, source-runtime-model") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry.execSteps_zero_events_iff_coreSteps") (autoDeps := false)
An executable path leaves the trace unchanged exactly when all its advances are internal.
:::

:::proof "named-entry-silent" (uses := "named-entry-event, named-entry-trace")
A successful external response increases trace length. Later advances preserve that prefix, so an unchanged endpoint rules out every such response.
:::

:::theorem "named-entry-effects" (parent := "execution") (uses := "named-entry-internal, named-source-entry, source-fuel-runner") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry.named_code_entry_event_bound, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry.export_entry_event_bound, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry.export_entry_returned_event_bound") (autoDeps := false)
A positive named code entry finishing with fuel $`f` and $`e` new events satisfies $`e+2 \le f`. For a successful return, an empty event suffix is equivalent to an internal path ending at the reported observation.
:::

:::proof "named-entry-effects" (uses := "named-entry-enter, named-entry-silent, named-entry-trace, named-entry-step")
Entry and terminal inspection cost one unit each without appending an event. Count events only in the intervening body advances. A successful terminal step reports the core result, so the internal path also recovers the observation.
:::

# Encoding full-width tags
%%%
tag := "encoding-full-width-tags"
%%%

:::definition "named-entry-tagstore" (parent := "execution") (uses := "physical-value-relation") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape.tagBytes, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape.prepareTags, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape.inputBytes") (autoDeps := false)
The embedding encodes the first tag, then either reuses its word for an equal argument or encodes the second tag independently. Its byte count excludes the closure.
:::

:::theorem "named-entry-inputcost" (parent := "execution") (uses := "named-entry-tagstore") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape.input_cost") (autoDeps := false)
Counting the closure, two immediate tags cost forty bytes. The maximum of 120 bytes occurs exactly when both tags require promotion and the embedding encodes them separately.
:::

:::proof "named-entry-inputcost"
Each large tag occupies an aligned header and eight payload bytes. Split on equality, sharing and the two immediate bounds.
:::

:::theorem "named-entry-tagstep" (parent := "execution") (uses := "named-entry-tagstore") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape.encode_total_cost") (autoDeps := false)
With sufficient space, encoding a single tag preserves the requested reserve. The immediate case leaves the entire heap unchanged. A promotion uses the previous cursor as its address.
:::

:::proof "named-entry-tagstep" (uses := "named-entry-promotion")
Use the immediate encoding equation or allocate a persistent natural and write both halves of the payload.
:::

:::theorem "named-entry-tagframe" (parent := "execution") (uses := "concrete-runtime-relation, physical-value-relation, refinement-witness") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape.warm_promote") (autoDeps := false)
A successful encoding extends the witness and preserves the same semantic runtime. A budget on the resulting heap gives the corresponding execution state. The word is valid at both tag-compatible kinds.
:::

:::proof "named-entry-tagframe"
Lift the heap relation, then carry globals, trace and closure tables through the extension. The host implementation is unchanged.
:::

:::theorem "named-entry-tagcache" (parent := "execution") (uses := "concrete-runtime-relation, refinement-witness") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape.warm_cache") (autoDeps := false)
Heap replacement preserves the lazy cache and closure allocation alignment under a witness extension that introduces no new closure descriptors.
:::

:::proof "named-entry-tagcache"
Transport the cache using the unchanged global slots and layout. Every closure descriptor in the extended witness already had a compatible allocation.
:::

:::theorem "named-entry-tagpair" (parent := "execution") (uses := "named-entry-tagstore, physical-value-relation") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape.prepare_tags") (autoDeps := false)
Given the computed input budget and a reserve, the embedding produces both argument words and carries the reserve forward. The words coincide exactly for equal tags that are immediate or deliberately shared.
:::

:::proof "named-entry-tagpair" (uses := "named-entry-tagstep, named-entry-tagframe, named-entry-readback")
After the first encoding, reuse its witness or extend it a second time. Equal words imply equal semantic inputs. Two independent promotions use strictly increasing addresses.
:::

:::theorem "named-entry-tagaliases" (parent := "execution") (uses := "closure-origin-receiverstates, physical-value-relation") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape.promoted_pair_four_physical_aliases") (autoDeps := false)
Encoding one large tag twice gives four distinct ordered pairs of argument words on the same heap. Each pair determines the same unique source argument array.
:::

:::proof "named-entry-tagaliases" (uses := "named-entry-promotion, named-entry-readback, closure-origin-word")
Both persistent cells decode to the tag. Choose either representation in each position and use uniqueness of semantic readback for the reverse direction.
:::


# Execution with prepared arguments
%%%
tag := "execution-with-prepared-arguments"
%%%

:::theorem "named-entry-warmstart" (parent := "execution") (uses := "closure-origin-receivermodule, concrete-runtime-relation") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape.warm_initial") (autoDeps := false)
The compiled receiver starts with the expected dispatch and descriptor tables, empty initializer list, valid cache and aligned witness at every fitting reserve.
:::

:::proof "named-entry-warmstart" (uses := "closure-origin-receivershape, closure-origin-receiverlowered, unified-reuse-closure-pap-initial")
Identify the symbolic module using determinism of lowering. Its successful adaptation supplies the initial cache relation.
:::

:::theorem "named-entry-warmentry" (parent := "execution") (uses := "closure-origin-receiverstates, lcnf-entry-condition") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape.warm_entry_iff") (autoDeps := false)
For the generated receiver, entry at forty bytes is equivalent to representation of both arguments, a related current store with that reserve, cache and closure alignment, and the three installed primitive laws. The concrete stack lists the second argument first.
:::

:::proof "named-entry-warmentry" (uses := "named-entry-equivalence, closure-origin-receiverexport, closure-origin-receiverkinds")
Specialize the bound-entry criterion to the generated caller row. Reverse the stack and invert its two parameter relations.
:::

:::theorem "named-entry-warmcapture" (parent := "execution") (uses := "closure-origin-receiverstates, physical-value-relation") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape.warm_capture") (autoDeps := false)
The first import constructs a live singleton closure from any represented first argument. It binds location zero in an extension of the input witness.
:::

:::proof "named-entry-warmcapture" (uses := "unified-reuse-closure-table-ids, unified-reuse-closure-pap-frame, unified-reuse-closure-table-inverse")
Resolve both table entries, then apply partial application with one represented capture and the forty-byte reserve.
:::

:::theorem "named-entry-warmcursor" (parent := "execution") (uses := "closure-origin-receiverstates") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape.warm_cursor") (autoDeps := false)
Successful capture on a heap with a valid frontier allocates at that frontier and advances it by forty bytes. The extension records the location and the one-field closure descriptor.
:::

:::proof "named-entry-warmcursor" (uses := "closure-origin-applystep, closure-origin-allocfacts")
Recover the exact allocated word from the host result. The frontier
is already aligned and the one-field layout occupies forty bytes.
:::

:::theorem "named-entry-warmfailure" (parent := "execution") (uses := "closure-origin-receiverstates") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape.partialApplyStep_project_return_heapCursor_le, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape.partialApplyStep_project_trap_addressSpaceExhausted") (autoDeps := false)
Every returning capture needs forty bytes of address space. With a decoded word and both table entries available, insufficient space produces the precise address-space exhaustion trap at the aligned end address.
:::

:::proof "named-entry-warmfailure" (uses := "closure-origin-applystep, closure-origin-allocfacts")
Invert a successful allocation to bound its extent. For the failure equation, evaluate the layout, table lookups and allocator guard in order.
:::

:::theorem "named-entry-warmcapacity" (parent := "execution") (uses := "closure-origin-receiverstates, physical-value-relation") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape.capture_iff_fits") (autoDeps := false)
On a related store with the installed tables and a represented capture, the first import returns if and only if forty bytes fit. The starting relation needs no positive reserve.
:::

:::proof "named-entry-warmcapacity" (uses := "named-entry-warmcapture, named-entry-warmfailure")
Use the necessary extent for one direction. For the converse, install the available forty bytes in the execution state and apply the capture theorem.
:::

:::theorem "named-entry-warmapply" (parent := "execution") (uses := "closure-origin-receiverstates") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape.warm_application") (autoDeps := false)
A miss followed by a hit consumes the singleton closure. Projecting the saved application yields a representation of the captured tag, even when several words could represent it.
:::

:::proof "named-entry-warmapply" (uses := "closure-origin-hosttests, closure-origin-hostconsumed, pap-source-snapshot")
Project the first captured tag from the application saved by the hit.
The consuming step preserves the store frame and heap cursor.
:::

:::theorem "named-entry-warmread" (parent := "execution") (uses := "closure-origin-receiverstates, physical-value-relation, return-post") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape.physicalValueRel_tagged_readTag, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape.warm_post") (autoDeps := false)
After consumption, the original second word satisfies the selected return postcondition over any stack suffix. Reading that word gives its source tag.
:::

:::proof "named-entry-warmread" (uses := "closure-origin-receiverwords, closure-origin-represented-return")
Use the heap relation to read the represented tag and transport the value relation to the binder’s result kind.
:::

:::theorem "named-entry-warmdistinct" (parent := "execution") (uses := "refinement-witness, physical-value-relation") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape.tagged_word_ne_mapped_location") (autoDeps := false)
No represented tag word can coincide with a mapped source heap location under a well-formed witness.
:::

:::proof "named-entry-warmdistinct" (uses := "closure-origin-receiverwords, closure-origin-word")
Immediate words have the wrong classification. The witness separates promoted addresses from mapped locations.
:::

:::theorem "named-entry-warmrun" (parent := "execution") (uses := "closure-origin-receiverstates, closure-origin-hostslots, return-post") (tags := "program-instance, retain-control") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape.warm_run") (autoDeps := false)
Given any represented input words, the compiled receiver succeeds exactly from four units of fuel and returns the second word unchanged. Both input tags remain readable and distinct from the freed closure. The inputs may alias each other.
:::

:::proof "named-entry-warmrun" (uses := "closure-origin-receiveraccepted, named-entry-warmcapture, named-entry-warmcursor, named-entry-warmapply, closure-origin-hostnumeric, closure-origin-hostagreement, closure-origin-hostfuel, closure-origin-hostreleased, named-entry-warmread, named-entry-warmdistinct")
Use the extended witness to retain both operands across capture and consumption. Only the four visited import slots matter. The projection needs a representation of the saved field, so the proof never chooses a unique address for that field.
:::

:::theorem "named-entry-prepared" (parent := "execution") (uses := "named-entry-tagstore, closure-origin-receiverstates, lcnf-entry-condition, concrete-export-termination, return-post") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape.prepared_export") (autoDeps := false)
For every receiver variant and every pair of unsigned 64-bit tags, the production encoder prepares an entry with room for the closure. The source returns the second tag from eight units of fuel. The compiled export returns its exact word from four, preserves the suffix and frees the closure. The final cursor includes precisely the preparation cost and forty bytes.
:::

:::proof "named-entry-prepared" (uses := "named-entry-inputcost, named-entry-warmstart, named-entry-tagpair, named-entry-tagcache, named-entry-warmentry, closure-origin-receiverrun, named-entry-warmrun, closure-origin-word")
Start from the checked compilation and reserve at most 120 bytes. Prepare both arguments, transport the cache and instantiate the entry criterion with the rejecting provider. Compose the source result and the concrete run at the generated export index.
:::

# Mixed argument lists
%%%
tag := "mixed-argument-lists"
%%%

:::definition "named-entry-portable" (parent := "execution") (uses := "source-value-forms") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry.Portable") (autoDeps := false)
A portable input needs no location from the caller’s heap. A full-width tag qualifies, even when the target needs a new cell for it. A heap object and a nonempty reuse token both require a location.
:::

:::definition "named-entry-rowbytes" (parent := "execution") (uses := "named-entry-tagstore, source-value-forms") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry.argumentBytes, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry.rowBytes") (autoDeps := false)
Charge each occurrence of a large tag separately. The total counts the heap space needed to embed the arguments before reserving space for the function body.
:::

:::definition "named-entry-embed" (parent := "execution") (uses := "named-entry-basic, abi-kinds-and-carriers") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry.embedLane?, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry.embedRow?, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry.embedInputs?") (autoDeps := false)
Look up the generated parameter kinds. Traverse the source arguments from left to right, using the production tag encoder or the scalar conversion. Push each resulting word onto the Wasm operand stack. A failed conversion or a length mismatch rejects the row.
:::

:::theorem "named-entry-embedsuffix" (parent := "execution") (uses := "named-entry-rowbytes, named-entry-embed") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry.rowBytes_cons, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry.embedRow?_suffix") (autoDeps := false)
The byte charge adds at the head. Whatever the initial stack suffix, the encoder computes the same heap and pushes the same prefix, or fails independently of the suffix.
:::

:::proof "named-entry-embedsuffix"
Induct on the kinds and split on the first encoding result. The success case reduces to associativity of stack concatenation.
:::

:::definition "named-entry-large" (parent := "execution") (uses := "named-entry-rowbytes") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry.isLargeTag") (autoDeps := false)
A tag needs a separate cell exactly when its payload exceeds the immediate bound.
:::

:::theorem "named-entry-rowcost" (parent := "execution") (uses := "named-entry-large, named-entry-rowbytes, named-entry-fresh, named-entry-portable") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry.rowBytes_eq_mul_countP, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry.rowBytes_eq_zero_and_portable_iff_freshEncodable, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry.rowBytes_le_mul_length, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry.rowBytes_append") (autoDeps := false)
The cost is forty bytes per large tag, additive across concatenation and at most forty times the row length. On portable inputs, zero cost is equivalent to fresh encodability throughout.
:::

:::proof "named-entry-rowcost" (uses := "named-entry-embedsuffix")
Compute the cost of each value by its constructor. Sum the indicator for a large tag and use nonnegativity to characterize a zero total.
:::

:::theorem "named-entry-embedtyped" (parent := "execution") (uses := "named-entry-embed, semantic-value-at-abi, named-entry-portable") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry.embedLane?_typed, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry.embedRow?_typed") (autoDeps := false)
Every successful embedding has the declared arity, a semantic ABI type for each argument and no borrowed locations. The implication needs no heap invariant.
:::

:::proof "named-entry-embedtyped" (uses := "named-entry-basic")
A successful tag branch fixes both kind and value form. Invert the basic conversion for every other successful lane, then induct on the row.
:::

:::theorem "named-entry-embedcut" (parent := "execution") (uses := "named-entry-embed") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry.embedRow?_append, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry.embedRow?_cut_unique, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry.embedRow?_cut") (autoDeps := false)
Cut a row after the same number of kinds and values. The composite computation factors through the unique intermediate heap and prefix, which has exactly the length of the cut.
:::

:::proof "named-entry-embedcut" (uses := "named-entry-embedsuffix")
Induct on the first row and use suffix preservation to identify the pushed prefix. Cancel the common suffix to prove uniqueness.
:::

:::theorem "named-entry-embedfresh" (parent := "execution") (uses := "named-entry-embed, named-entry-fresh, named-entry-freshinputs") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry.embedLane?_fresh, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry.embedRow?_fresh, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry.embedInputs?_fresh") (autoDeps := false)
On fresh-encodable values, the embedding preserves the heap and gives exactly the earlier stack, including rejection on an incompatible signature.
:::

:::proof "named-entry-embedfresh" (uses := "named-entry-embedsuffix, named-entry-refpick, named-entry-stackencoder")
Compare the two conversions on one lane. Induct with the same accumulator on both sides, then restore the caller suffix.
:::

:::theorem "named-entry-embedpair" (parent := "execution") (uses := "named-entry-embed, named-entry-rowbytes, named-entry-tagstore, closure-origin-receiverstates") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry.embedRow?_objectBoundary_pair, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry.rowBytes_objectBoundary_pair, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry.embedInputs?_objectBoundary_caller") (autoDeps := false)
On the two-argument receiver, the generic computation is exactly independent preparation of the two tags. It has the same heap, stack order and charge.
:::

:::proof "named-entry-embedpair" (uses := "closure-origin-receiverkinds")
Select the two object-compatible parameters and unfold both calls to the tag encoder, including either failure branch.
:::


# An exact allocation budget
%%%
tag := "exact-allocation-budget"
%%%

:::theorem "named-entry-embedend" (parent := "execution") (uses := "named-entry-tagstore") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry.encodeTagged_success_extent") (autoDeps := false)
On a valid frontier within the address space, every successful tag encoding advances the cursor by exactly the predicted cost. The next frontier remains valid and within range.
:::

:::proof "named-entry-embedend"
For an allocated tag, recover the object allocation and payload write. Read the bound from the allocator and the frontier invariant from the promoted object relation.
:::

:::theorem "named-entry-embedtrap" (parent := "execution") (uses := "named-entry-embed") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry.encodeTagged_error_addressSpaceExhausted, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry.embedLane?_tagged_none_of_addressSpaceExhausted, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry.embedLane?_tobject_none_of_addressSpaceExhausted") (autoDeps := false)
If fewer than forty bytes remain, a large tag raises address-space exhaustion at the aligned end address. Both tag-compatible input kinds reject it.
:::

:::proof "named-entry-embedtrap"
Evaluate the allocator guard before either payload write and propagate its error through both branches.
:::

:::theorem "named-entry-embedtotal" (parent := "execution") (uses := "named-entry-embed, named-entry-rowbytes, semantic-value-at-abi, named-entry-portable") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry.embedLane?_total") (autoDeps := false)
Every typed portable value can be embedded when its own charge and the requested remaining reserve fit. The resulting heap has exactly that charge deducted and retains a valid frontier.
:::

:::proof "named-entry-embedtotal" (uses := "named-entry-tagstep, named-entry-embedend, named-entry-basiclaw")
Use the production tag cost for an object value. Portability rules out a borrowed location. The remaining cases use the basic conversion on the unchanged heap.
:::

:::theorem "named-entry-embedextent" (parent := "execution") (uses := "named-entry-embed, named-entry-rowbytes") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry.embedRow?_extent") (autoDeps := false)
A successful row on a valid bounded frontier advances the cursor by the full row cost. This conclusion needs no estimate of the required space in advance.
:::

:::proof "named-entry-embedextent" (uses := "named-entry-embedsuffix, named-entry-embedend, named-entry-basiclaw")
Recover the exact change for the first encoding and use the new bounded frontier for the induction hypothesis.
:::

:::theorem "named-entry-embedfit" (parent := "execution") (uses := "named-entry-embed, named-entry-portable, named-entry-rowbytes, semantic-value-at-abi") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry.embedRow?_reject, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry.embedRow?_fits_iff") (autoDeps := false)
A row can be prepared with a specified reserve exactly when its arguments are typed and portable and their total charge plus that reserve fits. A bad type or a borrowed location anywhere rejects the row, regardless of earlier allocations.
:::

:::proof "named-entry-embedfit" (uses := "named-entry-embedtyped, named-entry-embedextent, named-entry-embedtotal, named-entry-embedsuffix")
For necessity, read the final cursor and undo the charge. For sufficiency, give the first lane enough space for every subsequent lane and the final reserve.
:::

:::theorem "named-entry-embedruntime" (parent := "execution") (uses := "named-entry-embed, physical-value-relation, concrete-runtime-relation") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry.embedLane?_runtime") (autoDeps := false)
One successful encoding with a post-allocation reserve extends the witness, preserves closure allocations and yields a represented word for the argument. The semantic runtime stays fixed.
:::

:::proof "named-entry-embedruntime" (uses := "named-entry-tagframe, named-entry-basiclaw")
A tag uses the execution-state transport for the production encoder. A basic lane leaves both the heap and the witness unchanged.
:::

:::theorem "named-entry-embedrows" (parent := "execution") (uses := "named-entry-embed, named-entry-portable, named-entry-rowbytes, concrete-runtime-relation, semantic-value-at-abi") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry.embedRow?_of_typed") (autoDeps := false)
A typed portable row with sufficient initial space produces a related stack in reverse order. The new witness extends the old one, the caller retains its reserve and the semantic runtime is unchanged.
:::

:::proof "named-entry-embedrows" (uses := "named-entry-embedtotal, named-entry-embedruntime, named-entry-embedsuffix")
Encode the head, then prepare the rest on its heap. Extend the head’s representation through the remainder of the computation and use suffix preservation to put it in the correct stack position.
:::

:::theorem "named-entry-embedread" (parent := "execution") (uses := "physical-value-relation, concrete-heap-relation") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry.embedRow_witnessExtension, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry.embedRow_tagged_readTag, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry.embedRow_tagged_readTag_witnessExtension") (autoDeps := false)
Every tagged argument in a related row has a word at the corresponding parameter position. Reading that word gives the original tag, also after a witness extension with a related heap.
:::

:::proof "named-entry-embedread" (uses := "named-entry-warmread")
Invert the row at the requested index. Only the two tag-compatible kinds are possible. Use their common readback result and transport the row through the extension.
:::


# Which inputs can enter a compiled function?
%%%
tag := "compiled-function-inputs"
%%%

:::definition "named-entry-available" (parent := "execution") (uses := "refinement-witness") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry.TagAvailable") (autoDeps := false)
A tag is available in a witness if it fits immediately or a concrete address for that payload has already been recorded. Other values impose no tag condition.
:::

:::theorem "named-entry-emptylocations" (parent := "execution") (uses := "refinement-witness, concrete-heap-relation") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry.liveHeapRel_empty_no_locations, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry.liveHeapRel_empty_locations_nil") (autoDeps := false)
An empty source heap forces the map of source locations to be empty. This allows separate concrete storage for promoted tags.
:::

:::proof "named-entry-emptylocations"
Read the reverse direction of the live heap relation at a putative mapped address. There is no source cell to supply.
:::

:::theorem "named-entry-availablefresh" (parent := "execution") (uses := "named-entry-available, named-entry-portable, named-entry-fresh") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry.portable_and_tagAvailable_initialWitness_iff, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry.encodeRef?_tagged_exists_iff_tagAvailable") (autoDeps := false)
Availability is the exact success criterion for encoding a tag with an existing witness. At the initial witness, portability together with availability reduces to fresh encodability.
:::

:::proof "named-entry-availablefresh" (uses := "named-entry-refpick")
Invert the tagged reference relation. An initial witness has no recorded promotions.
:::

:::theorem "named-entry-availableinputs" (parent := "execution") (uses := "named-entry-available, named-entry-portable, semantic-value-at-abi, physical-value-relation") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry.physicalValueRel_portable_of_no_locations, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry.physicalValueRel_exists_iff_of_no_locations, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry.constructorArgumentsRelated_exists_iff_of_no_locations") (autoDeps := false)
With no mapped locations, an argument row is representable exactly when it is semantically typed, portable and has all its large tags available.
:::

:::proof "named-entry-availableinputs" (uses := "named-entry-availablefresh, named-entry-basiclaw, named-entry-encoded")
A represented location would contradict the empty map. For a large tag use the recorded address, and for the remaining portable inputs use their ordinary lane representation.
:::

:::theorem "named-entry-availablerow" (parent := "execution") (uses := "named-entry-available, generated-declaration-row, named-entry-encoder") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry.encodeStack?_exists_iff_paramBindings_of_liveHeapRel_empty") (autoDeps := false)
After parameter binding on an empty source heap, a stack exists precisely when the generated bindings are typed and every argument is portable and available.
:::

:::proof "named-entry-availablerow" (uses := "named-entry-bindings, named-entry-encoded, named-entry-emptylocations, named-entry-availableinputs")
Replace stack existence with the physical row relation. Convert its semantic part to the binding criterion of the generated declaration.
:::

:::theorem "named-entry-storeentry" (parent := "execution") (uses := "lcnf-entry-condition, supported-export-package, concrete-runtime-relation, named-entry-encoder") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry.checked_store_entry_iff") (autoDeps := false)
For a checked, closure-flow-safe positive code entry with a selected result, some stack enters at the supplied store and witness exactly when the parameter encoder succeeds and the current state, cache, closure and primitive obligations hold. Several stacks can qualify.
:::

:::proof "named-entry-storeentry" (uses := "named-entry-classify, named-entry-result, named-entry-generated, named-entry-equivalence, named-entry-encoded, named-entry-actuals, named-entry-enter")
Select the declaration and generated export. Invert a bound entry to recover a represented row. Conversely use the represented row to construct the environment, named step and entry.
:::

:::theorem "named-entry-rowtransport" (parent := "execution") (uses := "supported-export-package, lcnf-entry-condition, return-post") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry.checked_embed_return_transport") (autoDeps := false)
For a represented row with a related runtime, aligned cache and closure state and installed primitive laws, the chosen export has the bound entry. A body result proved with an empty caller suffix then suffices for every suffix at the actual terminal runtime.
:::

:::proof "named-entry-rowtransport" (uses := "named-entry-checked, named-entry-transport")
Use the checked entry to obtain the arity and the unique binding. The named-call transport preserves the terminal state and gives an exact source fuel threshold.
:::

:::theorem "named-entry-embedexact" (parent := "execution") (uses := "named-entry-embed, named-entry-portable, named-entry-rowbytes, lcnf-entry-condition, supported-export-package, return-post") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry.checked_embedding_iff") (autoDeps := false)
Select a positive-arity code declaration with a result in a checked, closure-flow-safe program. Starting from the initial store, the independent embedding produces a bound entry exactly for typed portable arguments, space for preparation and the requested reserve, and the three primitive result laws. Returning from the export still requires a body-level proof.
:::

:::proof "named-entry-embedexact" (uses := "named-entry-classify, named-entry-result, named-entry-rowtransport, named-entry-required, named-entry-embedtyped, named-entry-embedextent, named-entry-embedrows, named-entry-tagcache, unified-reuse-closure-pap-initial")
For a successful entry, subtract the exact preparation cost from the final budget and recover the primitive laws from the frame. In the converse direction, prepare the row and transport the validated initial cache. Apply the return transport to this precise store and argument stack.
:::

# Projection after input preparation
%%%
tag := "prepared-projection"
%%%

:::theorem "named-entry-preparedprojection" (parent := "execution") (uses := "closure-origin-selected-value, closure-origin-row-fit, named-entry-embed, named-entry-rowbytes, named-entry-portable, semantic-value-at-abi, return-post") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry.checked_prepared_projection") (autoDeps := false)
Start with a nonempty portable row at the declared ABI. The two argument
rows fit at the capture count and the callback result refines the call
kind. The call can return a scalar or use the general object kind for an
object. Budget for input promotion, the closure and the requested reserve. Under the checked flow, saturation, shape, count
and width hypotheses, preparation succeeds and execution selects the indicated
position of the concatenated arguments. The source fuel cutoff remains eight
plus the schedule length. Every original tag is readable in the final heap,
as is the selected result whenever it is a tag. For every caller suffix,
the public postcondition at the declared result kind holds exactly when
a heap-only result selects a heap reference and a tag-only result selects
a tag. A sufficient static test is that the projected parameter kind
refines the declared result kind, even if the call slot is more general.
:::

:::proof "named-entry-preparedprojection" (uses := "closure-origin-selected-export, closure-origin-compatible-export, unified-reuse-closure-pap-initial, named-entry-embedrows, closure-origin-pipeline, named-entry-embedread, named-entry-warmread")
Establish the initial execution state at the combined cost. Embedding the
row preserves both closure tables and their alignment. Apply the projection
theorem at the resulting store. Extend the row relation to the final witness
and decode the input tags there. If the result is a tag, the value
relation forces the call kind to be object-like. The general object
representation then lets us read the tag from the final heap. Apply the
export criterion to the compatible slot, the exact run and its final
runtime relation. The projected parameter gives the sufficient test on
that same execution.
:::

:::theorem "named-entry-pairdomain" (parent := "execution") (uses := "closure-origin-trial, named-entry-freshinputs, named-entry-embed, named-entry-tagstore, named-entry-rowbytes") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.freshInputs?_entry_domain, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.rowBytes_entry, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.embedInputs?_entry") (autoDeps := false)
For a scheduled pair, the fresh encoder succeeds exactly when both payloads
fit in immediate words. On every heap the general embedding coincides with
independent tag preparation, placing the second word above the first.
Their byte costs agree.
:::

:::proof "named-entry-pairdomain" (uses := "closure-origin-classify, named-entry-freshdomain, named-entry-embedpair")
Use the actual entry parameter classifier. Apply the fresh domain criterion
to both tags and reduce the two embedding steps in source order.
:::

:::theorem "named-entry-pairsharing" (parent := "execution") (uses := "closure-origin-trial, named-entry-tagstore, named-entry-embed, named-entry-freshinputs") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.independent_vs_shared_equal_large_tag") (autoDeps := false)
For equal promoted payloads on a valid frontier with space for two promotions,
sharing and independent preparation both succeed. They produce different stacks
and cursors, though the arguments have the same meaning. The fresh encoder fails.
:::

:::proof "named-entry-pairsharing" (uses := "named-entry-pairdomain, named-entry-tagstep, closure-origin-word")
The first allocation is common. Sharing reuses its word. The independent
encoder advances once more and supplies the second address at the top
of the stack.
:::

:::theorem "named-entry-pairspace" (parent := "execution") (uses := "closure-origin-trial, named-entry-tagstore") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.prepareTags_addressSpaceBudget_iff, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.prepareTags_closureReserve_iff") (autoDeps := false)
At a valid frontier, preparing the pair and retaining a reserve is possible
exactly when the initial budget covers the chosen input cost plus that reserve.
A single captured argument needs a further forty bytes for the closure.
:::

:::proof "named-entry-pairspace" (uses := "named-entry-embedend, named-entry-tagstep")
Work forward through the two encodings to construct the remaining budget.
Conversely use the final positive cursor and the exact extent of each
successful encoding to recover the initial budget. Count a shared tag once.
:::

:::theorem "named-entry-pairlimit" (parent := "execution") (uses := "closure-origin-trial, named-entry-tagstore") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.sharing_advantage_closureReserve, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.sharing_advantage_prepare_exhausted") (autoDeps := false)
For two equal promoted tags, eighty available bytes but fewer than one
hundred and twenty allow a forty-byte closure reserve only with sharing.
With forty available bytes but fewer than eighty, independent preparation
itself exhausts the address space.
:::

:::proof "named-entry-pairlimit" (uses := "named-entry-pairspace, named-entry-tagstep, named-entry-embedtrap")
Compute the two input costs. In the smaller interval the first promotion
succeeds and the second requests an address beyond the limit.
:::

:::theorem "named-entry-pairprepare" (parent := "execution") (uses := "closure-origin-trial, named-entry-tagstore, concrete-runtime-relation") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.scheduled_prepare") (autoDeps := false)
For either sharing choice and any concrete provider, the compiled pair starts
with enough space for both tags and the closure. Preparation gives the exact
cursor, alias criterion, cache and closure table agreement, aligned allocations
and two represented words with forty bytes left in the budget.
:::

:::proof "named-entry-pairprepare" (uses := "named-entry-inputcost, unified-reuse-closure-pap-initial, closure-origin-validatepair, named-entry-tagpair, named-entry-tagcache")
The pair has no cache initializers. Establish the initial state at the worst
required cost and transport its cache relation and alignment across preparation.
:::

:::theorem "named-entry-pairflow" (parent := "execution") (uses := "closure-origin-trial") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.scheduled_closureFlowSafe") (autoDeps := false)
Either selector and every scheduled pair pass the closure flow check.
:::

:::proof "named-entry-pairflow" (uses := "closure-origin-flow")
Inspect both declarations. The caller follows the projection pattern and
the callee immediately returns a parameter.
:::


# The scheduled entry and its inverse
%%%
tag := "scheduled-entry"
%%%

:::theorem "named-entry-pairbinding" (parent := "execution") (uses := "closure-origin-trial") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.scheduled_parameters_bindParams_evalArgs, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.scheduled_callerEnv_evalArgs") (autoDeps := false)
Binding the two inputs gives the caller parameters. After binding the
closure, both arguments still evaluate to the same values. Binding the
callee parameters gives the indicated callee environment.
:::

:::proof "named-entry-pairbinding"
Evaluate the distinct variable lookups before and after the new binding,
then evaluate the singleton and paired argument arrays.
:::

:::theorem "named-entry-pairlocals" (parent := "execution") (uses := "closure-origin-trial, physical-value-relation") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.scheduled_constructorArgumentsRelated_iff, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.scheduled_entry_envLocalsRelated_iff, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.scheduled_constructorArgumentsRelated_iff_envLocalsRelated") (autoDeps := false)
The argument row relation, the two pointwise representation facts and
the environment relation in the lowered entry frame are equivalent.
:::

:::proof "named-entry-pairlocals"
Invert the two row constructors and the lookups for the two parameters.
Conversely these lookups account for every binding in the environment.
:::

:::theorem "named-entry-pairentry" (parent := "execution") (uses := "closure-origin-trial, lcnf-entry-condition, supported-export-package") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.scheduled_entry") (autoDeps := false)
The checked pair supplies a supported main export returning a general
object. A prepared state with the two represented arguments, the cache,
alignment, forty bytes and the primitive refinement laws gives the exact
first source step and the corresponding entry condition.
:::

:::proof "named-entry-pairentry" (uses := "named-entry-pairflow, closure-origin-classify, closure-origin-results, named-entry-checked")
Specialize the checked entry rule with the parameter and result classifiers.
The two bindings determine the environment.
:::

:::theorem "named-entry-pairinverse" (parent := "execution") (uses := "closure-origin-trial, lcnf-entry-condition, physical-value-relation") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.scheduled_entry_physicalValueRel, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.scheduled_entry_iff") (autoDeps := false)
For any supported export selecting the pair entry, the entry condition
recovers both physical arguments. At the generated function index, the
two representations and the current runtime, table, budget, cache, alignment
and primitive refinement conditions are also sufficient.
:::

:::proof "named-entry-pairinverse" (uses := "closure-origin-locals, named-entry-required, named-entry-pairlocals, named-entry-frame")
Recover the entry row from the two supported declarations and apply
the local environment equivalence. In the reverse direction, identify
the target function by adaptation and build its frame.
:::

:::theorem "named-entry-pairrun" (parent := "execution") (uses := "closure-origin-trial, return-post") (tags := "program-instance, retire-after-return") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.scheduled_run") (autoDeps := false)
With an admissible import count, a checked pair runs from any aligned
execution state over the empty source heap with matching closure tables,
two represented arguments and forty bytes. Both machines return the selected
value, and Wasm preserves any stack suffix. The source fuel threshold is
eight plus the number of count operations.
:::

:::proof "named-entry-pairrun" (uses := "closure-origin-pipeline, closure-origin-precise, closure-origin-object-row-fit, named-entry-pairflow, closure-origin-classify, named-entry-pairbinding, closure-origin-chosen")
The two general object parameters establish the argument condition.
Use the projection theorem with one captured and one supplied argument. Evaluate the two arrays and specialize the selected position
to the first or second parameter.
:::

:::theorem "named-entry-pairread" (parent := "execution") (uses := "closure-origin-trial, physical-value-relation, concrete-heap-relation") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.scheduled_readTag_readback, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.scheduled_answer_ne_unselected") (autoDeps := false)
After witness extension to a heap representing the consumed closure,
both inputs and the represented answer decode to the corresponding tags.
If the payloads differ, the answer cannot be the unselected word.
:::

:::proof "named-entry-pairread" (uses := "named-entry-warmread, named-entry-readback, closure-origin-word")
Transport both input relations. Read the tags in the same heap and use
uniqueness of the decoded payload. Semantic uniqueness also distinguishes
the unselected word at a well-formed witness.
:::


# Reading the closure after transfer
%%%
tag := "scheduled-closure"
%%%

:::theorem "named-entry-pairdead" (parent := "execution") (uses := "closure-origin-trial, concrete-heap-relation") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.deadHeader_closureMatchesStep_trap, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.consumed_dead_of_owners_eq_one") (autoDeps := false)
With one owner before transfer, the mapped closure is canonically freed.
A live-header read reports the dead address. Testing a closure match on
that address traps for every candidate.
:::

:::proof "named-entry-pairdead"
Use the dead-cell branch of heap refinement and read the canonical header.
The match operation fails at the initial header check.
:::

:::theorem "named-entry-pairlive" (parent := "execution") (uses := "closure-origin-trial, concrete-heap-relation") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.consumed_live_of_one_lt_owners") (autoDeps := false)
With more than one owner, the mapped address has a live nonpersistent
closure header. Its count is one less than before transfer, with the
dispatch target, arity two and one captured field intact.
:::

:::proof "named-entry-pairlive" (uses := "unified-reuse-closure-rc-accounting, closure-origin-liveheader")
Identify the consumed heap with the live heap at the decremented count.
Read the header and recover the dispatch and descriptor entries.
:::

:::theorem "named-entry-pairheader" (parent := "execution") (uses := "closure-origin-trial, concrete-heap-relation") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.consumed_header_cases, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.consumed_readLiveHeader_dead_iff, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.consumed_deadCellRel_iff, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.consumed_readLiveHeader_isOk_iff") (autoDeps := false)
The mapped closure has exactly two possible outcomes. Observing a dead
address is equivalent to having had one owner. A successful live-header
read is equivalent to having had more than one.
:::

:::proof "named-entry-pairheader" (uses := "closure-origin-enter, named-entry-pairdead, named-entry-pairlive")
The balance check keeps the count positive. Split on equality to one.
The two header reads have incompatible outcomes.
:::

:::theorem "named-entry-pairstored" (parent := "execution") (uses := "closure-origin-trial, concrete-heap-relation") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.consumed_stored_capture") (autoDeps := false)
If the closure survives, projecting its first field as a general object
succeeds. The field stores the captured word with zero high padding, and
the word decodes to the original first payload even when the caller
returned the second.
:::

:::proof "named-entry-pairstored" (uses := "named-entry-pairheader, named-entry-warmread, closure-origin-word")
Recover the allocation descriptor at the live address. Refine the
projection at its actual kind, widen to a general object, and inspect
the two halves of the stored slot. Decode the word in the final heap.
:::


# How many imports can a schedule need?
%%%
tag := "scheduled-width"
%%%

:::definition "named-entry-alternating" (parent := "execution") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.alternatingSchedule") (autoDeps := false)
For amounts from one through a chosen upper bound in increasing order,
increment the count by that amount and immediately decrement it by the
same amount.
:::

:::theorem "named-entry-alternatingcount" (parent := "execution") (uses := "named-entry-alternating") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.alternatingSchedule_rcBalance, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.alternatingSchedule_nodup, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.alternatingSchedule_eraseDups_length") (autoDeps := false)
If one plus the largest amount fits the header, the alternating schedule
is balanced and ends at one. All operations are distinct, so deduplication
leaves twice as many operations as there are amounts.
:::

:::proof "named-entry-alternatingcount" (uses := "unified-reuse-closure-rc-split")
Append one matched pair at a time. It returns the count to one, and
neither direction at the next amount has occurred before.
:::

:::theorem "named-entry-excesswidth" (parent := "execution") (uses := "closure-origin-trial") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.exists_balanced_schedule_exceeding_width, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.exists_compiled_schedule_exceeding_width") (autoDeps := false)
A balanced schedule can compile successfully while the symbolic module
has more imports than the size of the 32-bit index space. Thus successful
compilation and balance alone do not discharge the import bound in the
execution proof.
:::

:::proof "named-entry-excesswidth" (uses := "named-entry-alternatingcount, closure-origin-scheduledreturn")
Choose 2,147,483,645 amounts. The largest count fits. Twice the number
of amounts plus the eight fixed imports exceeds the index space. Use the
unconditional compilation part of the schedule theorem.
:::

:::theorem "named-entry-countspan" (parent := "execution") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.step_amount_le_of_prefix_range, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.step_amount_le_of_prefix_upper") (autoDeps := false)
If every prefix count lies in an interval, every operation changes the
count by at most the interval's width. A positive starting count that fits
the header lets us take one as the lower endpoint.
:::

:::proof "named-entry-countspan" (uses := "unified-reuse-closure-rc-split, unified-reuse-closure-rc-accounting")
Split immediately before and after each operation. Compare both prefix
counts and use positivity for the one-sided bound.
:::

:::theorem "named-entry-spanwidth" (parent := "execution") (uses := "closure-origin-trial") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.steps_eraseDups_length_le_of_prefix_range, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.steps_eraseDups_length_le_of_prefix_range_pos, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.steps_eraseDups_length_le_of_prefix_upper, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.distinct_count_le_uint32_of_prefix_range, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.physical_func_count_le_uint32_of_prefix_range, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.distinct_count_le_uint32_of_prefix_upper") (autoDeps := false)
An interval of width d permits at most twice d plus two distinct count
operations, including both directions at zero. Positive amounts alone
permit at most twice d. In particular a span at most 2,147,483,643
suffices for the import bound, independently of schedule length.
:::

:::proof "named-entry-spanwidth" (uses := "named-entry-countspan, closure-origin-amounts")
Apply the distinct amount bounds in both directions. Add eight for
the fixed imports and a further two when counting the defined functions.
:::


# A complete scheduled invocation
%%%
tag := "scheduled-invocation"
%%%

:::theorem "named-entry-scheduled" (parent := "execution") (uses := "closure-origin-trial, named-entry-tagstore, named-entry-embed, lcnf-entry-condition, return-post") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation.projection_prepared_returns") (autoDeps := false)
For every balanced schedule and either selector, compile once and prepare
any two full-width tags, optionally sharing equal payloads. At the resulting
entry the only remaining conditions are the three primitive refinement laws.
Under the import bound the selected tag returns with every caller suffix
preserved, and both inputs remain readable. The closure is released at one
owner. Otherwise it retains the decremented count and a readable capture.
:::

:::proof "named-entry-scheduled" (uses := "closure-origin-exact-post, closure-origin-physicalgap, closure-origin-physicalvalid, closure-origin-multiplicity, named-entry-pairentry, named-entry-pairprepare, named-entry-pairdomain, named-entry-pairinverse, named-entry-pairrun, named-entry-pairread, named-entry-pairheader, named-entry-pairstored, closure-origin-word")
Construct the generated export and its entry before imposing the execution
bound. Run from the prepared store. Establish the public return condition
at the exact final store and stack. Use the final witness to decode both
arguments and the result, inspect the header, and project the saved field
when the closure survives.
:::


# Effectful external calls under explicit pair refinement
%%%
tag := "named-effectful"
%%%

What does the compiler need to know about an external call that changes
the world? We test the {bpref "compiler-return-preservation"}[return
claim] on a program that invokes `tick : UInt64 → UInt64` twice. The
first call supplies both the argument and the world for the second.
The proof relates each source response to the installed target handler’s response at each call.

:::definition "named-effectful-program" (parent := "execution") (uses := "source-runtime-model, external_request_protocol, concrete-runtime-relation") (lean := "FirBlueprint.Targets.EffectfulNamedReturn.effectProgram, FirBlueprint.Targets.EffectfulNamedReturn.EffectfulHandlerRefines") (autoDeps := false)
`effectProgram` declares an external `tick (x : UInt64) : UInt64` and a main
function that binds `r := tick x`, binds `s := tick r`, and returns `s`.
`EffectfulHandlerRefines J I` is the local pair-refinement law on `tick`. From
any related concrete/source runtimes and a successful source call under `I`,
the target handler `J` succeeds with a witness-extending
`ConcreteExternalResponseRel` that allows arbitrary `world` updates and heap
changes, with no purity assumption and no target-run premise.
:::

:::theorem "named-effectful-compiled" (parent := "execution") (uses := "named-effectful-program") (lean := "FirBlueprint.Targets.EffectfulNamedReturn.compiled") (autoDeps := false)
The compiler lowers and validates `effectProgram`. Adaptation produces
the physical module with export `"main"` at index one. Host resolution
supplies a satisfying environment with the `tick` contract at import zero.
:::
:::proof "named-effectful-compiled"
Compute the symbolic module and its adaptation. Inspect the export and
the single resolved import, then check the host specification.
:::

:::theorem "named-effectful-preservation" (parent := "execution") (uses := "named-effectful-program, concrete-export-termination, named-source-entry, return-post") (tags := "program-instance, retain-control") (lean := "FirBlueprint.Targets.EffectfulNamedReturn.effectful_return_preservation") (autoDeps := false)
Assume the physical module for the two-call program, a host environment
satisfying its specification and the `tick` contract at import zero.
Take a pair of handlers satisfying `EffectfulHandlerRefines`, related
runtimes and the concrete handler installed. If the source returns on
input `a : UInt64`, it takes exactly eight steps and needs at least nine
units of fuel. For every caller stack suffix the export terminates with
`RefinedReturnPost` and the final world of the second response. Both
traces append the two events in order to their respective input traces.
:::

:::proof "named-effectful-preservation" (uses := "named-body-evidence")
Unwind the two source external calls from the returning run and apply
`EffectfulHandlerRefines` at each call, threading the updated runtime relation
and witness across both steps. Derive the target body weakest precondition
directly from `externalStep_of_refines` and `wp_external_let`, then lift the
empty-suffix export run to every caller stack suffix via
`namedReturn_of_entryTrace` without assuming any target execution premise.
:::

:::definition "named-effectful-handlers" (parent := "execution") (uses := "named-effectful-program") (lean := "FirBlueprint.Targets.EffectfulNamedReturn.counterSourceImpl, FirBlueprint.Targets.EffectfulNamedReturn.counterConcreteImpl, FirBlueprint.Targets.EffectfulNamedReturn.tickNondetSpec, FirBlueprint.Targets.EffectfulNamedReturn.shiftedSourceImpl, FirBlueprint.Targets.EffectfulNamedReturn.shiftedConcreteImpl") (autoDeps := false)
The counter returns the 64-bit sum of the input and the current world.
The shifted pair adds one more. Both increment the world once.
The source specification `tickNondetSpec` leaves the returned 64-bit
value unspecified, while fixing the world change, heap and next location.
:::

:::theorem "named-effectful-counter-spec" (parent := "execution") (uses := "named-effectful-handlers") (lean := "FirBlueprint.Targets.EffectfulNamedReturn.counterSourceImpl_satisfies_tickNondetSpec") (autoDeps := false)
Every successful source counter call meets `tickNondetSpec`.
:::
:::proof "named-effectful-counter-spec"
Inspect the request name and first argument. Only a call to `tick`
with a 64-bit scalar in that position can succeed. Reading the response
gives the world increment even when we forget the precise result.
:::

:::theorem "named-effectful-counter-response" (parent := "execution") (uses := "named-effectful-handlers, concrete-runtime-relation") (lean := "FirBlueprint.Targets.EffectfulNamedReturn.counter_response_refines") (autoDeps := false)
Given related runtimes and a successful source counter call on the
canonical `tick` request, the concrete counter succeeds with the matching
value and world. The same witness relates the responses. This single
call needs no address budget or compiler frame.
:::
:::proof "named-effectful-counter-response"
Compute both responses. Equality of the incoming worlds gives matching
sums and successors. The heaps and next location stay unchanged, so the
original witness still relates the heaps.
:::

:::theorem "named-effectful-counter" (parent := "execution") (uses := "named-effectful-program, named-effectful-handlers, concrete-export-termination, return-post") (tags := "program-instance, retain-control") (lean := "FirBlueprint.Targets.EffectfulNamedReturn.counter_handler_refines, FirBlueprint.Targets.EffectfulNamedReturn.counter_not_pure, FirBlueprint.Targets.EffectfulNamedReturn.counter_effectful_invocation") (autoDeps := false)
The two counter implementations satisfy `EffectfulHandlerRefines`.
For any related initial runtimes with the concrete counter installed
and any 64-bit input, the least source fuel is nine. The export advances
the world by two, appends the two exact events to the concrete input
trace and satisfies the return relation for every caller suffix.
:::
:::proof "named-effectful-counter" (uses := "named-effectful-counter-response, named-effectful-compiled, named-effectful-preservation")
Use the single response to establish the handler law. The first call
at input and world zero already changes the world. Supply the compiled
module and host facts to the preservation theorem and exhibit the
nine-fuel source run.
:::

:::theorem "named-effectful-controls" (parent := "execution") (uses := "named-effectful-program, named-effectful-handlers, return-post") (tags := "program-instance, retain-control") (lean := "FirBlueprint.Targets.EffectfulNamedReturn.nondeterministic_spec_insufficient, FirBlueprint.Targets.EffectfulNamedReturn.swapped_trace_rejected") (autoDeps := false)
`counterSourceImpl` and `shiftedSourceImpl` both satisfy `tickNondetSpec`.
On input zero in the initial world, the source counter returns one after
two calls. Installing `shiftedConcreteImpl`, which refines the shifted
source, gives three and violates `RefinedReturnPost`.
Swapping the two concrete events also violates `ConcreteTraceRel`.
:::

:::proof "named-effectful-controls" (uses := "named-effectful-counter-spec, named-effectful-compiled, named-effectful-preservation")
Use the source counter specification and check the shifted implementation
against the same specification. Apply preservation to the shifted pair.
Run the compiled export at a common fuel bound sufficient for both the assumed
counter postcondition and the derived shifted postcondition, and contradict
`1 = 3` from determinism of `Wasm.run`. For trace order, inspect index `0` of
`ConcreteTraceRel` to derive `1 = 0`.
:::

:::theorem "named-effectful-pure-laws" (parent := "execution") (uses := "named-effectful-program, named-effectful-handlers") (tags := "program-instance, retain-control") (lean := "FirBlueprint.Targets.EffectfulNamedReturn.pure_laws_do_not_select_tick") (autoDeps := false)
For the source counter, every target handler satisfies the conditional
integer, natural and scalar result laws in the compiler frame. The shifted
handler nevertheless fails `EffectfulHandlerRefines` for this counter.
:::

:::proof "named-effectful-pure-laws" (uses := "named-effectful-counter-spec")
Each law requires a successful source response with unchanged world.
Every successful counter response increments it. Thus none of the
three premises can hold. The effectful law applies at the very first
call with input and world zero, where the source returns zero and the
shifted handler returns one.
:::

The pure external admission rule requires a response of the specified
pure form. The three conditional laws alone cannot justify admitting an
effectful response.

## How much space does one external call need?

The {bpref "nat-uniform-incompatible"}[uniform address condition] fails
even on addition. A caller with 40 bytes of headroom also has a proof of
zero bytes of headroom. Asking a positive charge to fit every such bound
would require it to fit zero. Instead, start with the reserve for this
invocation, check the price of this response and give the remainder to
the continuation.

:::definition "paid-external-response" (parent := "contracts") (uses := "external_request_protocol, concrete-runtime-relation, invocation-budget, retained-reuse-facts") (lean := "FirBlueprint.Targets.Rooted.PaidResponseAt, FirBlueprint.Targets.Rooted.PaidExternalHandler") (autoDeps := false)
For a successful source response, `PaidResponseAt` relates the installed
handler to that response. Given related requests and runtimes, the result
kind, an available reserve and a cost within it, the handler must succeed.
Its response extends the witness, preserves closure allocations and
header capacity, transports ordinary cells and leaves headroom for
`reserve - cost`. The client can require an additional property of this
concrete response. `PaidExternalHandler` requires the law at every reserve
for requests and result kinds in its domain, with a price computed from
the source request, runtime and response.
:::

:::theorem "paid-call-evidence" (parent := "execution") (uses := "paid-external-response, external-call-shape, concrete-runtime-relation, invocation-budget") (lean := "FirTalos.Concrete.ConcreteStructuredExternalCallControl.decodeRequest, FirBlueprint.Targets.Rooted.paidExternalEvidence, FirBlueprint.Targets.Rooted.paidCallEvidence") (autoDeps := false)
A response law at the current reserve and a charge within it give
the host step and a related result. At a staged call they also
give a frame with the residual reserve. The successor store applies
the concrete response, including its heap and world updates.
:::
:::proof "paid-call-evidence" (uses := "abi-kind-refinement")
Decode at the declared parameter kinds, using directional refinement.
Identify the request from the import signature. Instantiate the law
on that request and carry its transports and additional property
through the host step.
:::

:::theorem "paid-external-advance" (parent := "execution") (uses := "paid-external-response, external-call-shape, rooted-spine, invocation-budget") (lean := "FirTalos.Concrete.ConcreteStructuredCodeFocus.advance_external_stage_of_shape, FirTalos.Concrete.ConcreteStructuredExternalCallControl.advance_call, FirTalos.Concrete.ConcreteStructuredExternalBindFocus.advance, FirBlueprint.Targets.Rooted.paidExternalAdvance") (autoDeps := false)
At a validated root external binding, assume the successful call shape,
the local response law and a price within the current reserve. Three
source steps and a finite generated Wasm path reach the continuation
with the result bound, the updated runtime, the same handler and the
remaining reserve. The concrete runtime is obtained by applying the
recorded response. Its additional property survives the binding.
:::
:::proof "paid-external-advance" (uses := "paid-call-evidence, rooted-binding-steps")
Stage the compiled arguments and decode the concrete request. Apply the
law at the reserve carried by this focus. Use the resulting call evidence
to run the host step and restore the validated continuation after the
local write. The focus still carries the three conditional pure laws.
The actual response law justifies the host call.
:::

:::theorem "paid-external-rows" (parent := "execution") (uses := "paid-external-response, external-site-rows, rooted-spine, invocation-budget") (lean := "FirBlueprint.Targets.Rooted.paidExternalAdvance_of_rows") (autoDeps := false)
For a binding with a nonempty list of arguments, recover the
static call shape from the current validated code. The caller
provides the external declaration, directional kind check,
operand evaluation, successful source response and its paid law.
:::
:::proof "paid-external-rows" (uses := "external-site-static, paid-external-advance")
Read the compiled rows at the current focus. Identify the requested
result kind and semantic arguments, transport the response law to
this site and use the binding step.
:::

:::theorem "paid-external-pure" (parent := "execution") (uses := "paid-external-response, pure-response-shape, invocation-budget") (lean := "FirBlueprint.Targets.Rooted.PaidResponseAt.ofPureShape") (autoDeps := false)
For a pure response of the declared kind, the three handler laws
supply the paid response law with exact cursor displacement by the
price. The {bpref "pure-response-advance"}[pure binding step] consumes
this law.
:::
:::proof "paid-external-pure" (uses := "pure-response-host")
Case split on the result shape. The integer and natural
allocation equations determine the new cursor. The scalar
response keeps the heap and witness unchanged.
:::

:::theorem "paid-external-return" (parent := "execution") (uses := "rooted-spine, concrete-export-termination, return-post") (lean := "FirBlueprint.Targets.Rooted.returnFocus, FirBlueprint.Targets.Rooted.terminalExport_of_rootedYield") (autoDeps := false)
A validated return with a represented local of compatible kind yields a
terminal state. Given the path from function entry, the terminal relation
and the exact source return, a property of the final store can be carried
into the export postcondition with empty caller suffix.
:::
:::proof "paid-external-return" (uses := "rooted-return-step, rooted-terminal-extraction")
Take the return step, extract the yielded state and finish the structured
path. The final control steps leave the store unchanged.
:::

### What a returning execution tells us

An external binding stages the arguments before the handler answers.
If the whole source execution returns, we can recover the answer and
continue from the very run that supplied it.

:::theorem "paid-external-direction" (parent := "execution") (uses := "external-site-rows, abi-kind-refinement, rooted-spine, semantic-value-at-abi") (lean := "FirBlueprint.Targets.Rooted.rows_directional_iff, FirBlueprint.Targets.Rooted.rows_raw_eq_emitted_of_kindsRefine, FirBlueprint.Targets.Rooted.rows_declared_eq_result, FirBlueprint.Targets.Rooted.rows_directional_of_wide, FirBlueprint.Targets.Rooted.rows_directional_of_signature, FirBlueprint.Targets.Rooted.rows_semanticValuesAtAbi") (autoDeps := false)
For a compiled external site, the directional check holds exactly when
the raw kinds refine the parameter kinds and the binding annotation
agrees with the result kind. At a compatible focus, successfully read
arguments then have the semantic types required by the callee.
A sufficient signature test excludes `object`, `tagged` and `erased`
parameters and excludes `object` and `tagged` results.
:::
:::proof "paid-external-direction" (uses := "external-site-wide, closure-origin-evalargs")
The compiler's argument evidence makes the raw and emitted kinds
agree under refinement. Type the raw values using the compiled reads
and the related local environment, then transfer them to the parameters.
For wide parameters, compatibility gives the required refinement.
:::

:::theorem "paid-external-returning" (parent := "execution") (uses := "paid-external-response, rooted-spine, external-site-rows, executable_evaluation, semantic-value-at-abi") (lean := "FirBlueprint.Targets.Rooted.paidExternalAdvance_of_returning, FirBlueprint.Targets.Rooted.paidExternalAdvance_of_returning_wide, FirBlueprint.Targets.Rooted.execSteps_split_of_done, FirBlueprint.Targets.Rooted.returningExternalLet_then, FirBlueprint.Targets.Rooted.returningExternalLet_then_wide") (autoDeps := false)
Consider a nonempty external call in a let binding at a validated root
focus. The continuation is arbitrary. Assume a returning source execution
of `n` steps, the external declaration and directional check, and a paid
handler law for the installed handler. For an actual successful call on
typed arguments, establish membership in the handler domain and show
that its price fits this invocation's reserve.

Three steps bind the response. The remaining `n - 3` steps reach the
same final source state with the same observation. The generated path
reaches the corresponding focus with the handler unchanged and the
price deducted. A proof for that shorter continuation can therefore
finish the target path. The wide version uses the signature test above.
:::
:::proof "paid-external-returning" (uses := "external-site-static, external-site-response, paid-external-direction, paid-external-rows, source-run-prefix, source-run-resume")
Recover the compiled site from validation. A failed operand read or
handler error would contradict the source return. Type the actual
arguments, apply the handler law at the current reserve and take the
paid step. Stopping after the three advances of this prefix gives
the state on the supplied execution. Pass the residual execution
and focus to the continuation proof and concatenate the target paths.
:::

:::theorem "paid-external-returning-export" (parent := "execution") (uses := "paid-external-response, supported-export-package, rooted-spine, executable_evaluation, concrete-export-termination, return-post") (lean := "FirBlueprint.Targets.Rooted.returningExternalLet_return_export, FirBlueprint.Targets.Rooted.returningExternalLet_return_export_wide, FirBlueprint.Targets.Rooted.focus_return_local_compatible") (autoDeps := false)
Suppose the body immediately returns the bound result. Start at the
export's function entry with the correct arity and the returning binding
hypotheses. Require that the compatible local result refines the export
result kind. The body takes four source steps. The export with empty
caller suffix satisfies the return relation and any store property
derived from the response evidence.
:::
:::proof "paid-external-returning-export" (uses := "paid-external-returning, paid-external-return")
Recover the return local and its compatibility from validation at
the resumed focus. Run the return step, identify the terminal state
by determinism and transfer the store property to the halted export.
:::

### A positive price and a zero price

:::theorem "paid-external-promotion" (parent := "execution") (uses := "tagged-arithmetic, lcnf-entry-condition, paid-external-response, concrete-export-termination, return-post") (tags := "program-instance, retain-control") (lean := "FirBlueprint.Targets.RootedPaidExternalExamples.promotedNatAdd_paidExternal_step, FirBlueprint.Targets.RootedPaidExternalExamples.promotedNatAdd_paidExternal_export, FirBlueprint.Targets.RootedPaidExternalExamples.promotedNatAdd_underpriced_fails_handler") (autoDeps := false)
For `2147483647 + 1`, both inputs are immediate and the result needs
40 bytes. The same fresh state satisfies the entry condition at 39
and 40 bytes. Only the latter covers the charge. The binding spends
all 40 bytes, the cursor moves from 1024 to 1064, and the export
returns for every caller suffix. The least source fuel is six.

Even allowing an arbitrary extra property, a uniform handler law that
prices this request at 39 bytes is false.
:::
:::proof "paid-external-promotion" (uses := "tagged-compiler, tagged-entry, tagged-path, numeric-space, paid-external-pure, paid-external-advance, paid-external-returning-export, named-body-evidence, mixed-pressure-entry")
The step test uses the explicit site. For the export, first construct
the four source steps independently. Apply the wide binding and return
rule with the pure response law at reserve 40, then account for named
entry and the caller suffix. For the pricing contradiction choose a different
heap with exactly 40 bytes left. Determinism fixes the same concrete
response under either price. Allocation reaches the address limit,
where the cheaper law would still promise one byte of headroom.
:::

The 39-byte entry at cursor 1024 illustrates a short certificate.
The {bpref "tagged-promotion-boundary"}[physical exhaustion example]
starts near the address limit.

:::theorem "paid-external-tick" (parent := "execution") (uses := "named-effectful-program, named-effectful-handlers, paid-external-response, rooted-spine") (lean := "FirBlueprint.Targets.RootedPaidExternalExamples.counter_paidExternalHandler, FirBlueprint.Targets.RootedPaidExternalExamples.shifted_fails_paidExternalHandler, FirBlueprint.Targets.RootedPaidExternalExamples.tick_paidExternal_step") (autoDeps := false)
The counter satisfies the handler law at zero cost. A validated tick
binding reads its operand, adds the current world, increments that world
and appends one concrete event without moving the cursor. The shifted
implementation fails the law for any price payable at input zero on
the initial runtime, even with no extra demand on the response.
:::
:::proof "paid-external-tick" (uses := "named-effectful-counter-response, paid-external-rows, external-site-static, paid-external-direction")
Reconstruct the request from the local read and the compiled signature.
Use the same single response as the direct proof. The unchanged heap
preserves the reserve. At the initial call the shifted target returns
one where the source returns zero.
:::

:::theorem "paid-external-export" (parent := "execution") (uses := "named-effectful-program, supported-export-package") (lean := "FirBlueprint.Targets.RootedPaidExternalExamples.effectProgram_supported_export") (autoDeps := false)
The supported export for the two-call program has function index one,
one parameter and two locals, all of kind `uint64`.
:::
:::proof "paid-external-export" (uses := "named-effectful-compiled, named-entry-generated")
Recover the generated declaration and its export from the same
compilation. The export selects the generated function. Read the
parameter and local kinds from the lowered function.
:::

:::theorem "empty-globals-of-empty-layout" (parent := "contracts") (uses := "concrete-runtime-relation") (lean := "FirBlueprint.Targets.RootedPaidExternalExamples.empty_globals_of_empty_layout") (autoDeps := false)
If the concrete runtime represents the source runtime and its static
global layout is empty, the source has no global bindings.
:::
:::proof "empty-globals-of-empty-layout"
The first source binding would require a matching concrete slot.
An empty layout leaves no such slot.
:::

:::theorem "paid-external-returning-pair" (parent := "execution") (uses := "named-effectful-program, named-effectful-handlers, entry-frame-bundle, invocation-budget, paid-external-response, executable_evaluation, concrete-export-termination, return-post") (tags := "program-instance, retire-after-return") (lean := "FirBlueprint.Targets.RootedPaidExternalExamples.effectProgram_body_returning_via_paidExternal, FirBlueprint.Targets.RootedPaidExternalExamples.effectProgram_returning_via_paidExternal") (autoDeps := false)
Fix the two-call program but allow any source implementation and
installed handler satisfying the paid tick law. Assume a successful
source return, the entry conditions including the three conditional
pure laws, and an empty concrete global layout. The reserve must cover
the first price and the sum of the two prices on successive responses.

The body takes seven steps. With named entry, the least source fuel
is nine. The export preserves every caller suffix and any store property
derived from the two related responses and their additional guarantees.
:::
:::proof "paid-external-returning-pair" (uses := "named-entry-generated, named-entry-frame, empty-globals-of-empty-layout, named-effectful-compiled, paid-external-returning, paid-external-return, named-body-evidence")
Use the generated declaration to enter the body. Pass the first
response, the remaining source steps and the reduced reserve to the
second binding. Its argument is the first result. Subtract the first
price from the sum bound and finish at the return local. Both calls
use the same installed handler.
:::

:::theorem "paid-external-counter" (parent := "execution") (uses := "named-effectful-program, named-effectful-handlers, entry-frame-bundle, invocation-budget, concrete-export-termination, return-post") (tags := "program-instance, retire-after-return") (lean := "FirBlueprint.Targets.RootedPaidExternalExamples.counter_effectful_via_paidExternal_of_layout, FirBlueprint.Targets.RootedPaidExternalExamples.counter_effectful_via_paidExternal, FirBlueprint.Targets.RootedPaidExternalExamples.counter_effectful_initial_via_paidExternal") (autoDeps := false)
For related runtimes with the concrete counter installed, assume a clear
failure channel, agreement of closure tables, ABI alignment of allocated
closures, an address budget and an empty concrete global layout.
The source returns exactly when fuel is at least nine. The export
preserves every caller suffix and the heap cursor, advances the world
by two and appends exactly the two expected events to the original
concrete trace. The generated initial store supplies all these entry
facts at reserve zero.
:::
:::proof "paid-external-counter" (uses := "paid-external-returning-pair, named-effectful-pure-laws, paid-external-tick")
Construct the eight source steps independently with the counter handler.
Specialize the two-call theorem at zero cost. The two response laws
give the ordered events, world increments and unchanged cursor.
:::

### Two limits of the binding rule

:::theorem "paid-external-staged-rejection" (parent := "execution") (uses := "named-effectful-program, rooted-spine, external-site-rows, external-site-source, executable_evaluation") (tags := "program-instance, retain-control") (lean := "FirBlueprint.Targets.RootedPaidExternalExamples.staging_does_not_imply_returning_or_responds") (autoDeps := false)
At the first tick on input zero, the rejecting source handler allows
a validated focus and a directional site. The source stages the call
and reaches the external request, yet no response succeeds and no
execution from that focus returns.
:::
:::proof "paid-external-staged-rejection" (uses := "named-entry-generated, named-entry-frame, named-effectful-compiled, external-site-static, external-site-response")
Construct the entry and the first source step. The handler rejects
the resulting request. A returning execution would supply a response.
:::

:::theorem "paid-external-direction-control" (parent := "execution") (uses := "paid-external-response, external-site-rows, rooted-spine, semantic-value-at-abi, external-call-shape, executable_evaluation") (tags := "program-instance, retain-control") (lean := "FirBlueprint.Targets.RootedPaidExternalExamples.DirectionalCounterexample.coarseTObject_to_preciseObject_refutes_dropping_dir") (autoDeps := false)
A compiled call passes a tagged zero from a `tobject` local to an
`object` parameter. There is a validated focus, a zero-price handler
law and a four-step returning source body. Yet the operand lacks the
required semantic type. No concrete request at that parameter kind
relates to the source request, and the successful call shape fails.
:::
:::proof "paid-external-direction-control" (uses := "named-entry-generated, named-entry-frame, external-site-static, abi-kind-refinement")
Build the export and its initial frame, then read the actual compiled
kinds. The emitted kind is still `tobject`. The handler law applies
only to related requests, so it cannot establish the missing relation.
:::

### Which stores can enter the proof?

The {bpref "named-effectful-counter"}[direct counter proof] needs only
runtime relatedness and the installed handler. The two proofs share
the {bpref "named-effectful-counter-response"}[response to a single call].
They differ in what they require before the first instruction.

:::theorem "witness-choice-tables-control" (parent := "contracts") (uses := "concrete-runtime-relation, entry-frame-bundle") (lean := "FirBlueprint.Targets.RootedPaidExternalExamples.witnessChoice_fixed_witness_tables_disagree") (autoDeps := false)
Two witnesses can relate the same initial store to the empty source
runtime and both satisfy closure allocation alignment, while only one
agrees with the store's closure tables.
:::
:::proof "witness-choice-tables-control"
Start with the module's dispatch and descriptor tables. Append one
name to the witness's dispatch table, leaving the store unchanged.
The empty heap still satisfies the allocation conditions, but the
dispatch tables now have different lengths.
:::

The entry condition `Focus` allows a choice of witness. To exclude a
store, we must rule out every such choice.

:::theorem "concrete-runtime-no-address-budget" (parent := "contracts") (uses := "concrete-runtime-relation, invocation-budget") (lean := "FirBlueprint.Targets.RootedPaidExternalExamples.concreteRuntimeRel_not_implies_addressSpaceBudget_zero") (autoDeps := false)
A concrete runtime can represent the empty source state and still lack
an address budget for every reserve, including zero.
:::
:::proof "concrete-runtime-no-address-budget"
Place the cursor eight bytes beyond the word modulus and give the
symbolic memory that length. Alignment and the lower bound hold, and
there are no live objects. Even a zero reserve would require the cursor
to be at most the modulus.
:::

:::theorem "paid-external-counter-domain-separations" (parent := "execution") (uses := "named-effectful-handlers, rooted-spine, invocation-budget, entry-frame-bundle, concrete-export-termination, return-post") (tags := "program-instance, retain-control") (lean := "FirBlueprint.Targets.RootedPaidExternalExamples.overLimitCursor_direct_but_no_paid_or_focus, FirBlueprint.Targets.RootedPaidExternalExamples.dirtyFailure_direct_but_no_focus, FirBlueprint.Targets.RootedPaidExternalExamples.unusedGlobal_direct_but_no_focus") (autoDeps := false)
For each 64-bit input there are three examples of stores representing
the empty source state. The first has a cursor beyond the address limit,
the second a pending failure, and the third one uninitialized global.
In each case the export returns the input plus one, reaches world two
and records both events for every caller suffix. No reserve gives the
required entry `Focus` for the exhibited export and store, regardless
of the witness.
:::
:::proof "paid-external-counter-domain-separations" (uses := "paid-external-export, named-effectful-counter")
Apply the direct proof to each store. Any proposed entry frame must
use that same store. Project its budget, clear failure channel or
global layout, respectively. The first store violates the
budget for the same reason as the {bpref "concrete-runtime-no-address-budget"}[symbolic example].
The second violates the frame condition before the call clears the
failure. In the third case the module declares no cached globals, yet
the store has a slot.
:::

These examples concern the inputs admitted by the theorem. The generated
initial store still satisfies the stronger entry conditions. The first
example is symbolic. The other two also run as Wasm regression tests.
