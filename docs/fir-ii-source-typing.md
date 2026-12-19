# FIR II · Waves D and E · Where do closure arguments get their types?

[Source dispatch](../blueprint/FirBlueprint/Targets/PapSourceDispatch.lean)
supplies the callee-typing premise of
[the two-module dispatch theorem](../blueprint/FirBlueprint/Targets/PapRelocatedEntry.lean#L191)
when a named function receives a partially applied function and calls it
with exactly the missing arguments. The conclusion includes a source
execution and the two conditional direct-body entries. The
[Blueprint chapter](../blueprint/FirBlueprint/Chapters/ClosureTargets.lean)
follows the argument under `pap-source-dispatch`.

## D1 · Where precision comes from

A `tobject` local can hold a heap object or a tagged immediate. The
[captured UInt64 projection](../blueprint/Tests/CapturedClosureEntry.lean)
motivates a rule for both the capture and the supplied operand. In the
observed final LCNF the compiler boxes each at a coarser local kind than
the boxed wrapper expects. The interpreter always heap-boxes a UInt64.
An operation known only to return a `tobject` cannot justify that inference.

Keep the compiler and its dispatch table unchanged. On ordinary edges,
check directional refinement. For narrower uses, recover a more precise
kind from the operation that bound the variable. Check the raw argument
before any lowering of a void slot to an erased argument. The proof has
no rule converting an arbitrary source value into an erased value.

## D2 · Entry, production and allocation

[SourceEntry and Capture](../blueprint/FirBlueprint/Targets/PapCaptureTyping.lean)
start at the body of an internal declaration. The client supplies typed
inputs at its effective kinds and their actual parameter bind.
[OperandSteps](../blueprint/FirBlueprint/Targets/PapOperandTyping.lean)
starts with no additional bindings. Each successful let computes a
non-tagging box or a storage-free immediate constructor. The newest
binding shadows an earlier one. A freely chosen precise environment
after the last operation would move the obligation to the use site.

`Capture.allocate` uses the target lookup, its effective row, the
original operand list, directional refinement and successful reads.
For any proper prefix, including the empty one, it proves the allocating
source step, the live payload at that address and its typed prefix.
The address is below the next allocation. No typing of other heap cells
is required to prove this step.

## D3 · Identity and the full row

[NamedHop](../blueprint/FirBlueprint/Targets/PapNamedTransfer.lean)
checks the intermediary's arguments against its own effective row.
An optional nonpersistent increment can retain the reference. Read the
variable at any specified argument index and recover that same reference
from the named bind under distinct parameter identifiers. Producer lets
in the receiver may allocate above the cell but may not shadow the
selected parameter.

Check the supplied arguments against the remaining kinds. Observe the
two source steps that push the bind frame and enter code with that frame
stack unchanged. Invert the take at the live address before release.
The last-owner case can kill the parent. The shared case may retain
captures. Success is observed, so this argument does not establish
availability of those retains. Code entry and the unchanged frames
[force saturation](../blueprint/FirBlueprint/Targets/CallSaturation.lean).
The exact bind and the typed row in capture-first order follow.

## D4 · What dispatch still requires

[Parameter binding](../integration/talos/FirTalos/ConcreteFinalLcnfTyping.lean#L955)
and [indexed lookup](../blueprint/FirBlueprint/Targets/ReturnKindAt.lean#L126)
type each callback binding. The proof also identifies the closure, the
take and the declaration in the same program. No target execution,
matcher hit or unrelated physical argument row supplies these facts.

Wave C still needs a matching compiled site, typed caller locals,
distinct callback parameters, unique declaration names, ordinary
initial selection, origin of the called payload, object-like
result annotations and space for reference counts. Each instance of
`EntersDirectBody` requires its own lowering, adaptation, host and
instruction equations, related store and physical bindings. Neither
module borrows the other's indices.

## E · Where the stores come from

[Receiver dispatch](../blueprint/FirBlueprint/Targets/PapReceiverStores.lean)
needs origin only for the reference being called. Lift the allocating
site through the producer lets to the enclosing declaration. This
witnesses membership in the source scan. Neither prior heap origin nor
validation is required for this argument.

For consumers that do need origin of every live cell, a separate proof
uses ordinary validation, origin of incoming live closures and empty
joins and frames at internal entry. The named fixture passes validation
even though the stronger closure flow check rejects its receiver.

The direct and filtered paths share a source list of allocations.
A storage-free constructor makes no change. A box records its type and
value. Each module supplies successful concrete boxes for this list.
Refinement extends the witness and preserves the closure pointer and
both tables. The required runtime relation moves from the indirect call
back to the named call, after any retain. The independent
`source_dispatch_both` still accepts directly related stores at dispatch.

[Allocation](../blueprint/FirBlueprint/Targets/PapAllocationStores.lean)
can supply that earlier relation. It starts with a related runtime at
the partial application, a related physical capture row, matching tables
and successful allocation on the decoded lanes. It proves
the host helper returns the mapped pointer and performs any permitted
retain. If each receiver input has a matching physical non-tagging
scalar, a byte budget after the retain suffices to build the receiver
stores and leave the requested reserve. The two proofs compose through
`ReceiverStores`. The dispatch
proof does not invoke this particular producer, so callers can also
supply an independently established store.

## Wave F. From the caller to the selected arm

[NumericHop](../blueprint/FirBlueprint/Targets/PapNamedPrefix.lean)
starts just before the capture reads. It requires a related caller
frame, the emitted partial argument row, readable operands,
module-specific layout, table and adapter facts, successful physical
closure allocation on the decoded lanes, retain capacity and enough
bytes for one UInt64 box. The caller must supply the matching scalar
in a slot distinct from the closure binder. The numeric instruction
shapes remain hypotheses. We have no general extraction from lowering.

[The path](../blueprint/FirBlueprint/Targets/PapNumericPrefix.lean)
runs the operand loads, partial application, local binding, optional
retain, named arguments, internal call and receiver box. It derives
the capture relation, receiver store and closure local. For a source
prefix with that same single allocation,
[compiled_dispatch_both](../blueprint/FirBlueprint/Targets/PapCompiledPrefix.lean)
uses the source dispatch theorem to enter the selected arm in each
module. The receiver stack is empty and the caller frame is saved.
The broader source and store theorems remain available independently.

The [replay regression](../bugs/FIR-BUG-wasm-none-named-replay-import.md)
checks the import at the actual numeric call. Matching only the target
and arity can select another capture descriptor.

## Wave G. From a hit to its arguments

The successful host match yields a saved application and a runtime
related to the source after taking the closure. The closure header
itself can be dead by then. The dispatch predicates now carry the
actual captures, and `DispatchFrom` names the runtime at the match.
The predicates retain the path to the selected arm.

[Projection](../blueprint/FirBlueprint/Targets/PapSnapshotField.lean)
uses the same source value at the stored and formal kinds. For instance,
a stored `.tobject` need not refine a formal `.object` directly. It can
support the emitted projection, and the source type proves that the
result represents the value at the formal kind. The pair, object and
warm-call proofs share this argument.

[Assembly](../blueprint/FirBlueprint/Targets/PapSnapshotLoads.lean)
covers any typed prefix, including the empty row. An erased slot emits
zero. For other slots use the projection import of the current module.
Both paths in `compiled_dispatch_both` now continue through these loads
with the saved frames unchanged. No new caller premise is needed.

## Wave H. Recover facts from allocation

[Successful allocation](../blueprint/FirBlueprint/Targets/ClosureAllocation.lean)
already identifies the target and descriptor, checks the arity and
determines the extent of the object. The two checked IDs
[look up their original entries](../blueprint/FirBlueprint/Targets/ClosureTableIds.lean).
The caller no longer supplies the IDs, forward and inverse equations,
or the arity bound in `NumericHop` or `NamedHop.allocate_store`. A
successful projection trace also supplies its own target ID. A proof
that allocation succeeds remains a separate obligation.

The general host equation is shared by the raw capture, warm cursor,
address-space and relocation proofs. The cold address calculation is
an instance of the warm one. The [numeric local return](../blueprint/FirBlueprint/Targets/PapProjectionRun.lean)
serves both the declaration-body proof and the two-input padded module.
It covers arbitrary stack suffixes, code following the return and host types.
Keep the fuel thresholds, byte-level readback and relocation controls
when comparing these results with future general return proofs.

The [projection family](../blueprint/FirBlueprint/Chapters/ClosureTargets.lean)
has two return proofs scheduled for review. Replacing
`filtered_projection_returns` or `padded_export` requires the exact
source and target fuel thresholds, both sharing modes, physical word
identity and the same compiler guarantees, including arbitrary permitted
padding for the second theorem. Preserve the width counterexample,
the run from an already prepared store, ordinary and filtered store
equivalence, relocation before validation and the printed-name
acceptance boundary as independent controls.

## Wave I. Enter the adapted callback

[Operand typing](../blueprint/FirBlueprint/Targets/PapOperandTyping.lean)
locates every new object binding in the interval allocated by the
receiver. When that interval has one element, the binding must point to
the fresh box. The receiver now returns the actual local write and the
witness for the physical box. The matcher extends this same witness.

[Supplied operands](../blueprint/FirBlueprint/Targets/PapSuppliedOperands.lean)
are checked by `readsBoxInputs`. Every variable must be an object
produced by the receiver and map to its box destination. Erased arguments
need no slot. The proof uses the compiler's argument row, the adapter and
the source evaluation. It admits repeated reads. Other receivers still
reach the capture boundary under the previous hypotheses.

[Internal lookup](../blueprint/FirBlueprint/Targets/PapResumeIndex.lean)
recovers the function and ordered parameter bindings from the selected
module. The projection and resumption proofs share that lookup.
[Callback entry](../blueprint/FirBlueprint/Targets/PapCallbackEntry.lean)
uses the actual argument values, strengthens their types from the complete
source row and executes the supplied instructions and call. The path
starts at the original caller and ends before the first callback
instruction. It saves the result write, dispatch labels and caller frames.
The result holds separately for each module and its numeric indices.

The source execution and numeric prefix shapes are still hypotheses.
The slot check alone cannot prove the receiver was lowered from the
given source. The executable fixtures exercise those shapes. They leave
a closed Lean instantiation of the full numeric prefix open.

## Wave K. Void positions in actual captures

The [argument trace](../blueprint/FirBlueprint/Targets/EvaluatedArguments.lean)
pairs operands with values once. The allocation proof supplies the
semantic types of the captured prefix. At a void formal the only typed
value is erased. [Normalization](../blueprint/FirBlueprint/Targets/PapVoidOperands.lean)
can therefore select an equivalent ordinary row for the instructions
that partial compilation emitted. The original raw instructions may
differ. For a captured variable, one sequence reads a local and the
other produces a constant zero. The caller proof keeps the actual
compiler equation and drops the raw-code equality.

The [erasure probe](../blueprint/Tests/ErasureProbe.lean) records why the
semantic premise matters. Passing a live box through a void capture can
change the sharing bit observed in FIR from the one Wasm returns.
The [void operand](../bugs/FIR-BUG-wasm-none-observable-void-operand.md)
and [checked decrement](../bugs/FIR-BUG-wasm-none-erased-projection-checked-dec.md)
cards separate these hand-built examples from claims about Lean output.
They pass the initial supported-program check and fail the stronger
unified-program check. Successful compilation alone leaves this open.

## Wave L. Receiver assignments and saved frames

The [assignment check](../blueprint/FirBlueprint/Targets/PapImmediateWrites.lean)
recognizes constant writes and imports for small storage-free constructors.
It resolves the call against the actual module. The proof protects the
closure and the input before the box, then the closure and the box
destination. The same unprotected local can be overwritten. This guard
suffices for executing the numeric prefix. It leaves correspondence
with the source lets as a separate obligation.

[Dispatch](../blueprint/FirBlueprint/Targets/PapCompiledPrefix.lean)
records the receiver frame size and the exact saved caller locals.
Each assignment costs two steps. Empty sequences on both sides
recover the previous three-step box. Neither this count nor the
presence of a saved frame proves that the callback returns.

## Wave M. The same callback state

The [binding domain](../blueprint/FirBlueprint/Targets/NamedAlias.lean)
characterizes every successful lookup, even when parameters repeat.
Distinct identifiers let us recover the value at a particular position.
[Parameter initialization](../blueprint/FirBlueprint/Targets/PapParameterFrame.lean)
uses the actual formal row and the physical arguments to relate that
lookup to the initial Wasm local.

One inversion of the observed source invocation gives both the bind
and the runtime after taking the closure. Selection consumes the bind
directly. At the matched arm, the take determines that same runtime.
When the operand check succeeds, the two paths in
[`compiled_dispatch_both`](../blueprint/FirBlueprint/Targets/PapCompiledPrefix.lean)
each establish `FirTalos.Concrete.StateRelated` at the start of the
callback. The state relation uses the function, locals, store and
witness of that very execution. The two modules may use different
indices and witnesses.

**Next experiment.** Derive the caller's closure read and argument
availability from compilation and the source bindings. Numeric shapes
and source entry remain hypotheses. Callback execution, resumption and
the adequacy of the reconstructed semantics remain separate obligations.

## Reproduction and limits

From `blueprint/` with the normal Talos setup and FIR cache environment,
run the following checks.

```sh
lake build FirBlueprint.Targets.PapCompiledPrefix
lake env lean Tests/PapSource.lean
# Independent diagnostic for the erasure cards
lake env lean Tests/ErasureProbe.lean
```

[PapSource](../blueprint/Tests/PapSource.lean) instantiates the source side and obtains the conditional paths for
an arbitrary UInt64 with the closure at parameter index one, a raw erased
slot, two heap boxes and an unused formal. Executions of both modules
check the returned box and a saved stack suffix. A variable in the
same erased slot exercises distinct raw and partial instructions.
The regression checks the emitted constant directly. Both capture
forms also run with nullary constructors before and after the box.
At the immediate tag limit the whole program uses 128 bytes. The
next tag needs 40 more bytes and fails the assignment check while
still returning the same value. A separate source control
adds a competing closure of the same arity and tests both ownership cases.
The padded named example compares host operations with actual executions
for shared and last-owner calls. An unused declaration moves the callback
from header ID one to zero under filtering. Two distinct boxed payloads
separated by an erased slot check capture order, child reference counts
and the result in both modules. Another callback takes two reads
of the fresh box separated by an erased argument. The static check
rejects a parameter slot, a missing binding and a shadowing immediate.
An incompatible unused formal still permits a source return, whereas
the required refinement fails. [LiveMatcherProbe](../blueprint/Tests/LiveMatcherProbe.lean)
exhibits the trap in both target modules.

[RelocatedEntry](../blueprint/Tests/RelocatedEntry.lean) has no named
intermediary. It remains an independent test of relocation and return.
Keep ordinary lowering available for opaque host closures. General
underapplication chains, projections through dictionaries and arbitrary
intervening effects remain outside this rule. Captures from the pinned
Lean compiler test the proposed domain. The reconstructed LCNF semantics
still require a separate [adequacy argument](../blueprint/FirBlueprint/Chapters/SemanticResearch.lean).
