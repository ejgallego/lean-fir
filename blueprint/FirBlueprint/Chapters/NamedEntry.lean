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

# Recovering arguments from generated locals
%%%
tag := "argument-readback"
%%%

:::theorem "named-entry-classify" (parent := "execution") (uses := "wasm-support-check") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry.declarationParameterKinds_of_checked") (autoDeps := false)
In a checked compilation with safe closure flow, every declaration found by name has one ABI kind per parameter.
:::

:::proof "named-entry-classify" (uses := "closure-origin-parameters")
Successful supported lowering and closure-flow safety give the support judgment. Apply the parameter classification theorem to the selected declaration.
:::

:::theorem "named-entry-result" (parent := "execution") (uses := "abi-kinds-and-carriers, wasm-support-check") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry.abiKind?_of_effectiveResult_some, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry.effectiveResult_ne_none_iff_abiKind?_some, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry.effectiveResult_eq_none_iff_void_of_checked, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry.declarationResult_dichotomy_of_checked") (autoDeps := false)
For a declaration in that program, either the declared result is void and the effective result is absent, or the effective kind refines the single declared result.
:::

:::proof "named-entry-result"
Inspect the effective-result computation. An effective kind requires a successful single-result classification. For the other direction, the support check eliminates classification errors.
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

:::proof "named-entry-retype"
Transport every physical representation along the extension. For each new kind, apply semantic reclassification to the existing lane. In the converse direction forget the physical representation.
:::

:::theorem "named-entry-precise" (parent := "execution") (uses := "physical-value-relation, semantic-value-at-abi") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry.physicalValueRel_tobject_to_object_iff_of_extends, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry.physicalValueRel_tobject_to_tagged_iff_of_extends, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry.inputs_tobject_to_object_iff_of_extends, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry.inputs_tobject_to_tagged_iff_of_extends") (autoDeps := false)
A general object argument can be read at a precise heap kind exactly when the source reference is a heap location. The corresponding criterion for the tagged kind is a tagged source value. This applies within a longer argument row.
:::

:::proof "named-entry-precise" (uses := "named-entry-retype")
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

:::proof "named-entry-promotion"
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

:::proof "named-entry-tagaliases" (uses := "named-entry-promotion, named-entry-readback")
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

:::proof "named-entry-warmcapture" (uses := "unified-reuse-closure-table-ids, unified-reuse-closure-pap-frame")
Resolve both table entries, then apply partial application with one represented capture and the forty-byte reserve.
:::

:::theorem "named-entry-warmcursor" (parent := "execution") (uses := "closure-origin-receiverstates") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape.warm_cursor") (autoDeps := false)
Successful capture on a heap with a valid frontier allocates at that frontier and advances it by forty bytes. The extension records the location and the one-field closure descriptor.
:::

:::proof "named-entry-warmcursor" (uses := "closure-origin-cursor")
Read the allocation address from the returned word and recover the natural cursor using its machine-word bound.
:::

:::theorem "named-entry-warmfailure" (parent := "execution") (uses := "closure-origin-receiverstates") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape.partialApplyStep_project_return_heapCursor_le, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape.partialApplyStep_project_trap_addressSpaceExhausted") (autoDeps := false)
Every returning capture needs forty bytes of address space. With a decoded word and both table entries available, insufficient space produces the precise address-space exhaustion trap at the aligned end address.
:::

:::proof "named-entry-warmfailure"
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

:::proof "named-entry-warmapply" (uses := "closure-origin-hosttests, closure-origin-hostconsumed")
Recover the actual field kind from the application relation and show that it refines the requested object kind. The consuming step preserves the cursor.
:::

:::theorem "named-entry-warmread" (parent := "execution") (uses := "closure-origin-receiverstates, physical-value-relation, return-post") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape.physicalValueRel_tagged_readTag, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape.warm_post") (autoDeps := false)
After consumption, the original second word satisfies the selected return postcondition over any stack suffix. Reading that word gives its source tag.
:::

:::proof "named-entry-warmread" (uses := "closure-origin-receiverwords")
Use the heap relation to read the represented tag and transport the value relation to the binder’s result kind.
:::

:::theorem "named-entry-warmdistinct" (parent := "execution") (uses := "refinement-witness, physical-value-relation") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape.tagged_word_ne_mapped_location") (autoDeps := false)
No represented tag word can coincide with a mapped source heap location under a well-formed witness.
:::

:::proof "named-entry-warmdistinct" (uses := "closure-origin-receiverwords")
Immediate words have the wrong classification. The witness separates promoted addresses from mapped locations.
:::

:::theorem "named-entry-warmrun" (parent := "execution") (uses := "closure-origin-receiverstates, closure-origin-hostslots, return-post") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape.warm_run") (autoDeps := false)
Given any represented input words, the compiled receiver succeeds exactly from four units of fuel and returns the second word unchanged. Both input tags remain readable and distinct from the freed closure. The inputs may alias each other.
:::

:::proof "named-entry-warmrun" (uses := "closure-origin-receiveraccepted, named-entry-warmcapture, named-entry-warmcursor, named-entry-warmapply, closure-origin-hostnumeric, closure-origin-hostagreement, closure-origin-hostfuel, closure-origin-hostreleased, named-entry-warmread, named-entry-warmdistinct")
Use the extended witness to retain both operands across capture and consumption. Only the four visited import slots matter. The projection needs a representation of the saved field, so the proof never chooses a unique address for that field.
:::

:::theorem "named-entry-prepared" (parent := "execution") (uses := "named-entry-tagstore, closure-origin-receiverstates, lcnf-entry-condition, concrete-export-termination, return-post") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape.prepared_export") (autoDeps := false)
For every receiver variant and every pair of unsigned 64-bit tags, the production encoder prepares an entry with room for the closure. The source returns the second tag from eight units of fuel. The compiled export returns its exact word from four, preserves the suffix and frees the closure. The final cursor includes precisely the preparation cost and forty bytes.
:::

:::proof "named-entry-prepared" (uses := "named-entry-inputcost, named-entry-warmstart, named-entry-tagpair, named-entry-tagcache, named-entry-warmentry, closure-origin-receiverrun, named-entry-warmrun")
Start from the checked compilation and reserve at most 120 bytes. Prepare both arguments, transport the cache and instantiate the entry criterion with the rejecting provider. Compose the source result and the concrete run at the generated export index.
:::
