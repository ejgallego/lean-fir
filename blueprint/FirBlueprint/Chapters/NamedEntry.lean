import FirBlueprint.Targets.NamedChecked
import FirBlueprint.Targets.NamedReceiver
import FirBlueprint.Targets.NamedMeter
import FirBlueprint.Targets.NamedTrace
import FirBlueprint.Targets.NamedNullary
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

:::theorem "named-entry-arity" (parent := "execution") (uses := "named_call_arity_split") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry.bindParams_size_eq") (autoDeps := false)
A successful binding has one argument for every parameter.
:::

:::proof "named-entry-arity"
The length check precedes the fold that extends the environment. A mismatch returns an error.
:::

:::theorem "named-entry-arguments" (parent := "execution") (uses := "named-entry-arity, wasm-support-check") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry.lookup_bindParams_getElem, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry.wasmSupported_decl_param_fvarIds_nodup, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry.lookup_bindParams_of_wasmSupported, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry.bindParams_args_injective, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry.bindParams_args_injective_of_wasmSupported") (autoDeps := false)
In a supported declaration the environment recovers each argument at its parameter identifier. Two argument arrays bound to the same environment must coincide.
:::

:::proof "named-entry-arguments" (uses := "lcnf-hygiene-check")
Hygiene gives distinct parameter names. Later bindings preserve the lookup of every earlier parameter. Read both arrays at the same identifier and use their common length.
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

:::proof "named-entry-cost" (uses := "named-entry-meter, named-entry-first, named-entry-step")
The invocation control has zero local charge. The binding selects the body transition, so the zero-charge rule applies with the original runtime.
:::

:::theorem "named-entry-terminal" (parent := "execution") (uses := "executable_step_function, finite_machine_steps, return_and_unreachable") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry.execSteps_terminal_unique, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry.executeStep_done_returned") (autoDeps := false)
Two terminating executable paths from the same state with the same external implementation agree on length, last state and observation. A successful return has yielded control and no remaining frames.
:::

:::proof "named-entry-terminal"
Compare the paths one advance at a time. A done result cannot also advance. At the final state inspect the control that produced the successful observation.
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

:::proof "named-entry-event"
Follow each heap operation through the core transition. The allocation and reference-count operations leave both fields unchanged, including recursive release. Only resumption constructs an event.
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

:::theorem "named-entry-generated" (parent := "execution") (uses := "supported-export-package") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry.named_generated_export") (autoDeps := false)
For a closure-flow-safe program accepted by the unified compiler, a named code declaration with a classified single result selects a generated row and a supported export. Both have the same function and effective result kind. The physical index adds the import count to the symbolic index.
:::

:::proof "named-entry-generated"
Recover the declaration name from lookup and invert the three pipeline stages. Use the same lowered declaration to construct the row and its canonical export in the unfiltered context.
:::

:::theorem "named-entry-actuals" (parent := "execution") (uses := "concrete-state-relation") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry.arity, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry.entryEnv") (autoDeps := false)
Suppose the generated row has known parameter kinds and the reversed stack inputs represent the source arguments at those kinds. Both arities agree with the declaration. Binding determines a unique environment related to the initial target locals.
:::

:::proof "named-entry-actuals"
Count the semantic and physical sides of the argument relation separately. Use the generated parameter list to identify the local slots, then bind the arguments in declaration order.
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

:::theorem "named-entry-checked" (parent := "execution") (uses := "lcnf-entry-condition, supported-export-package, concrete-runtime-relation") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry.checked_entry") (autoDeps := false)
Select the export once for a checked program and positive-arity declaration with known parameter and result kinds. For every represented invocation satisfying the current store conditions, primitive laws and byte reserve, the resulting binding gives the production entry condition and the exact first step. The environment also determines the source inputs.
:::

:::proof "named-entry-checked" (uses := "named-entry-generated, named-entry-actuals, named-entry-arguments, named-entry-frame, named-entry-enter")
Use the same generated row for the function layout, effective ABI and cached names. Build the frame from the invocation, recover the arguments by hygiene and use the selected declaration for the transition. No future step or target execution is assumed.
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

:::theorem "named-entry-suffix" (parent := "execution") (uses := "return-post, supported-export-package, concrete-export-termination") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry.exportCallerSuffixTransport_at") (autoDeps := false)
A successful supported export with the correct parameter count and an empty caller suffix satisfies the corresponding return postcondition for every suffix.
:::

:::proof "named-entry-suffix" (uses := "named-entry-stack")
Export lookup fixes the internal function index. At every sufficient fuel apply the stack result and keep the same refinement witness and physical return word.
:::

:::theorem "named-entry-transport" (parent := "execution") (uses := "named-source-entry, return-post, concrete-export-termination, supported-export-package") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry.transport") (autoDeps := false)
Fix a named call with positive arity, a successful parameter binding and the correct target parameter count. Suppose every matching successful body path gives the export return at its actual terminal runtime with an empty caller suffix. A successful named run then gives the same return for every suffix. For a body path of $`n` advances, the named fuel threshold is $`n+2`.
:::

:::proof "named-entry-transport" (uses := "named-entry-enter, named-entry-step, named-entry-fuel, named-entry-suffix")
Remove the entry advance from the run, recover the full body path and prepend the advance again. Both paths end at the same state. Apply the body theorem there and restore the caller suffix. The fuel pays for entry, the body advances and the last inspection.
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

:::theorem "named-entry-example" (parent := "execution") (uses := "closure-origin-receiverstates, lcnf-entry-condition, concrete-export-termination, admission-interface, return-post") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry.receiver_bridge") (autoDeps := false)
All four receiver annotations admit a real instance of the transport theorem for every pair of encodable tags with rejecting externals. The generated entry satisfies the forty-byte reserve. Uniform current-step admission fails for this program, yet the export returns at the actual terminal runtime for every caller suffix.
:::

:::proof "named-entry-example" (uses := "named-entry-transport, named-entry-receiver, closure-origin-receiverroot, closure-origin-receiverfunded, closure-origin-receiverslots, closure-origin-hostcompiled, closure-origin-receiverrun")
Use the empty-suffix compiled run as the body result. The six-step execution identifies its final runtime, and the generated row fixes its result ABI. The named bridge supplies the suffix and the seventh advance. The earlier capture gives the independent admission obstruction.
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
