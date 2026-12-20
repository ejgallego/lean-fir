# Types and ownership across named closure calls

[Source dispatch](../blueprint/FirBlueprint/Targets/PapSourceDispatch.lean)
supplies the callee-typing premise of
[the two-module dispatch theorem](../blueprint/FirBlueprint/Targets/PapRelocatedEntry.lean#L212)
when a named function receives a partially applied function and calls it
with exactly the missing arguments. The conclusion includes a source
execution and the two conditional direct-body entries. The
[Blueprint chapter](../blueprint/FirBlueprint/Chapters/ClosureTargets.lean)
follows the argument under `pap-source-dispatch`.

## Where precision comes from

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

## Entry, production and allocation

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

## Identity and the full row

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

The same [source proof](../blueprint/FirBlueprint/Targets/PapSourceDispatch.lean)
also supports constructing those steps. Check the receiver body once
with only its selected parameter known. Any caller supplying the same
remaining arity can use this check. Follow its actual argument into
the parameter table. A successful take at the live address identifies
the exact target and captures. With an internal callback and the full
remaining row, `source_dispatch_both_of_flow` constructs entry. With a
shorter nonempty row, `NamedHop.underapply_of_flow` reaches the continuation
with a fresh live closure. Both results keep the local check for the
continuation. Neither claims that ownership permits every take.

## What dispatch still requires

[Parameter binding](../integration/talos/FirTalos/ConcreteFinalLcnfTyping.lean#L955)
and [indexed lookup](../blueprint/FirBlueprint/Targets/ReturnKindAt.lean#L126)
type each callback binding. The proof also identifies the closure, the
take and the declaration in the same program. No target execution,
matcher hit or unrelated physical argument row supplies these facts.

Dispatch needs a matching compiled site, typed caller locals,
distinct callback parameters, unique declaration names, ordinary
initial selection, origin of the called payload, object-like
result annotations and space for reference counts. Each instance of
`EntersDirectBody` requires its own lowering, adaptation, host and
instruction equations, related store and physical bindings. Neither
module borrows the other's indices.

## Where the stores come from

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
and the input resource bounds described [below](#what-must-fit-before-allocation). It proves
the host helper returns the mapped pointer and performs any permitted
retain. If each receiver input has a matching physical non-tagging
scalar, a byte budget after the retain suffices to build the receiver
stores and leave the requested reserve. The two proofs compose through
`ReceiverStores`. The dispatch
proof does not invoke this particular producer, so callers can also
supply an independently established store.

## From the caller to the selected arm

[NumericHop](../blueprint/FirBlueprint/Targets/PapNamedPrefix.lean)
starts just before the capture reads. It requires a related caller
frame, emitted partial and named argument rows, module-specific
layout, table and adapter facts, retain capacity and the bounds
for allocating the closure and one UInt64 box. The caller must supply the matching scalar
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

## From a hit to its arguments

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

## Recover facts from allocation

[Successful allocation](../blueprint/FirBlueprint/Targets/ClosureAllocation.lean)
already identifies the target and descriptor, checks the arity and
determines the extent of the object. The two checked IDs
[look up their original entries](../blueprint/FirBlueprint/Targets/ClosureTableIds.lean).
This lets any successful projection trace supply its own target ID.
The [allocation proof](#what-must-fit-before-allocation) builds the
equation from the selected lookups, arity bound and budget. Neither
direction requires the caller to prove inverse table lookups.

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

## Enter the adapted callback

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
given source. The [concrete example](#a-concrete-use-of-the-general-theorem) checks the shapes by reduction on one program
and uses them to instantiate the full numeric prefix.

## Void positions in actual captures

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

## Receiver assignments and saved frames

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

## The same callback state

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

## How the pointer reaches the receiver

The [forwarding proof](../blueprint/FirBlueprint/Targets/PapForwarded.lean)
connects the named argument compiler to the source bind. A void
argument must evaluate to the erased value. In particular the position
containing the new closure cannot be void. Its compiled instruction
therefore reads the binder's local. Every other read is either another
use of that local or a lookup in the related caller frame. This proves
availability before the write, even though the slot acquires its new
value only at the write.

The [receiver lookup](../blueprint/FirBlueprint/Targets/PapNamedPrefix.lean)
uses uniqueness to exclude a shadowing import. Its parameter count
follows from lowering, adaptation and the full source bind. It needs
no result kind. The two-module theorem supplies both facts. For callers
that already have a numeric module, the prefix rule can still take these
two facts directly without a lowering derivation.

## What must fit before allocation?

[ClosureResources](../blueprint/FirBlueprint/Targets/ClosureResources.lean)
asks for a representable arity, the two selected IDs and a budget for
the closure layout and the desired reserve. These checks are independent
of the decoded payload. From a related runtime and arguments,
[allocation](../blueprint/FirBlueprint/Targets/PapAllocationStores.lean)
constructs the heap and address and proves the reserve remains. The
prefix spends that reserve on one UInt64 box. Conversely, any successful
allocation with that reserve recovers the input checks. This direction
also identifies the old address with the aligned input cursor.

## A concrete use of the general theorem

The example in [PapSource](../blueprint/Tests/PapSource.lean) supplies
the actual ordinary and filtered lowerings, adapted modules and resolved
hosts. The index of the allocation import changes from 7 to 5 and the
receiver's index from 9 to 7. For any UInt64 input, stack suffix and
outer frames, the original proof began immediately after the first box in the
caller. It identifies that heap by boxing in the initial store. It then
runs the generated prefix and reaches the related callback state in
either module. This checks that the numeric premises can all hold at
once. The [export test](#an-exported-execution) also executes the initial box and both returns.

The [compiler test](../blueprint/Tests/CapturedClosureEntry.lean)
separately compiles six Lean entries. Compare the source result and
three lowerings against Lean on three input pairs. Repeat each host
execution with a wrapper that records the closure's live reference count
at successful matches. A single use consumes the last reference.
Repeated use takes the same pointer from two references to one, then
releases it. Check the caller suffix, the final capture row and erased
lanes on the original executions.

## Returning a parameter

The [projection proof](../blueprint/FirBlueprint/Targets/PapProjectionReturn.lean)
continues from the two states reached at callback entry. The source witness
records the actual bind frame. If the body returns a parameter, its name has
a value in the bound environment. Two internal steps yield that value and
restore the receiver with its original join points.

The adapted body reads a local and begins a return. The following two
steps restore the saved receiver and write its result slot. The remaining
labels cost one step per missed candidate plus one for the selected arm.
The proof stops at the receiver reload. It preserves the post-take store
and identifies the returned word at exactly the kinds supported by the
source value. A declared result kind alone supplies no such proof here.
Other locals after assignment may need separate reasoning.

When receiver and caller both return their bindings, the remaining source
path takes four steps with an empty outer stack. The Wasm tail takes eight
steps from the reload to the caller's returning state. The result slot
in the caller must fit and the receiver must return one word. The general
dispatch and entry rules still support non-projecting bodies.

## An exported execution

The test [PapSource](../blueprint/Tests/PapSource.lean) now supplies
the entire path for one program family. For each UInt64 input and either
target filter, the proof locates the actual `main` export, executes the
initial box and the two calls, resumes both bindings and applies structured
machine adequacy. With sufficient fuel, `runProgram` returns the captured
source box. `Wasm.run` returns its mapped pointer above the original stack
suffix, with the failure channel clear. Reading the box in the final heap
recovers the input. The [live box rule](../blueprint/FirBlueprint/Targets/BoxedRead.lean)
also replaces a private inversion in the shared capture continuation.

This test uses concrete instruction rows checked by reduction. Its
arbitrary-stack and arbitrary-frame intermediate result retains the old
entry check. A successful read of the returned box does not establish a
general exported observation relation or equivalence to Lean execution.

## Deriving room for the receiver result

The [validated read rule](../blueprint/FirBlueprint/Targets/PapValidatedRead.lean)
uses the local reference check already performed by Talos. The last
instruction of the generated dispatch is a reload. Its index is therefore
valid in the receiver that contains the sequence. This argument needs no
identity between the symbolic function used to resolve an index and the
numeric receiver. The lower-level frame lemma still accepts a bound directly.

## Which kind did the projection establish?

A bare return introduces no local. Successful compilation therefore
selects a binder from the parameter row. Its name suffices to recover
a value from the source binding, even with repeated parameter names.
The exact position of a value can still require distinct names.

The [symbolic check](../blueprint/FirBlueprint/Targets/PapProjectionValidation.lean)
runs before adaptation. Compiler insertion yields distinct names, so
the validator's index and the compiler's list lookup agree. The return
passes Lean compatibility. Related locals supply semantic typing at
the selected binder kind. Together these establish the broad object
representation for an object-family result. The exported example also needs
a heap pointer to decode the box. The [compiled path](#where-did-the-instructions-and-pointer-come-from) recovers this fact from the
operand that produced it.

[PapSource](../blueprint/Tests/PapSource.lean) also builds a callback by
hand that returns a tagged immediate from a `tobject` parameter through
an `object` result. The source returns tag one. Ordinary lowering, early
filtering and late pruning all return word three. This refutes a heap-only
inference from compatibility. It makes no claim about what Lean emits.
Raw projections of a byte and a void parameter through the same result
type fail the symbolic stack check during adaptation.

## What survives the two calls?

The caller may need a local it never passed to either callee. The
[return proof](../blueprint/FirBlueprint/Targets/PapProjectionReturn.lean)
keeps the original closure address in the witness after the receiver
has taken the closure. Even a dead closure can still have this mapping.
Reading the heap through it would require separate liveness evidence.

For a receiver that immediately returns the new binding, six Wasm
steps from its reload and two source steps from its return restore
the original caller. The proof transports the saved environment,
reconstructs its closure binding and uses the general bind frame rule
to resume at an adapted continuation. This needs aligned dimensions,
an object-family closure local, the result slot and a word related at
the caller's result kind. The shorter direct return proof still covers
callers for which we have no relation on the other locals.

## Where did the instructions and pointer come from?

[Function selection](../blueprint/FirBlueprint/Targets/PapResumeIndex.lean)
now supplies the actual compilation context. Matching function indices
in successful lowering and adaptation recover the body and its terminal
instructions. At a partial application, the [caller proof](../blueprint/FirBlueprint/Targets/PapCallerCode.lean)
identifies the capture, optional increment, named call, result slot
and remaining adapted code. It still takes the argument compiler rows,
call indices, result annotation and closure lookup as inputs.

The [receiver proof](../blueprint/FirBlueprint/Targets/PapReceiverCode.lean)
recovers the symbolic receiver from the actual call index. The
declaration supplies the parameter order and the compiler supplies
the refined local kinds. Both functions use the same box rule. The
adapted indirect let splits at the compiled dispatch, followed by its
store and the actual adapted continuation. The source lets ending
in a return also account for the absence of an extra terminal marker.
The export check still computes parameter and local kinds, operand
rows, import indices and table entries for this program.

The [return rule](../blueprint/FirBlueprint/Targets/AdapterReturn.lean)
uses the symbolic body and the resolved indices. It applies to the receiver,
the pair and object programs, and the captured addition example. The
[binary request proof](../blueprint/FirBlueprint/Targets/BinaryNaturalRequest.lean)
uses operation metadata and the two represented arguments. Neither step
needs preservation of a particular compiled addition. This lets the PAP
proofs import the rules independently of that example.

A callback's formal parameters may be less precise than the values
used to call it. [The operand proof](../blueprint/FirBlueprint/Targets/PapNamedTransfer.lean)
types the bound environment using the captured and supplied operands
before widening. Both rows follow the same insertion order. This
recovers the heap fact for the captured box in the export test.

The two boxes can contain the same number. The executable receiver
test therefore checks which address comes back. A fresh result binder
preserves the other slot. Reusing the earlier local name overwrites
that slot under raw lowering, even with successful adaptation. Reusing
a parameter name instead leads to a duplicate local in the symbolic
module. The supported source validator rejects both repeated binders.

A second program keeps a distinct box in the caller. Across ordinary
lowering, early filtering and late pruning, the host returns the saved
pointer and its original payload. The test varies ownership and the
closure annotation, including a tagged annotation. The allocation
operation ignores that annotation. A heap pointer still does not
satisfy a tagged representation requirement.

## Returning a different receiver local

The [receiver](../blueprint/FirBlueprint/Targets/PapReceiverCode.lean)
resolves the result binder and the return variable independently.
For a direct return the two lookups coincide. For a different variable,
the source binding survives the let and the corresponding Wasm slot
keeps its word. Successful adaptation bounds the store index. The
ordered bindings separate the new box slot from the forwarded closure
parameter, without requiring every write to follow the parameters.

The [compiled prefix](../blueprint/FirBlueprint/Targets/PapCompiledPrefix.lean)
also recovers the live box after the closure take. The box and the
closure occupy distinct cells. Taking the closure can increase the
box's reference count, so the proof keeps a positive lower bound and
the payload. The [return proof](../blueprint/FirBlueprint/Targets/PapProjectionReturn.lean)
transports the box word across the result write and uses the selected
word in the same six Wasm and two source steps as the direct case.

The export regression exercises both choices for every UInt64. Both
boxes hold that same input. Injectivity of the location map separates
their words, and the live read checks the returned payload. This
covers a local return after a projecting callback. General code after
the store still needs its own continuation proof.

## Which cells need room for an increment?

The [source dispatch proof](../blueprint/FirBlueprint/Targets/PapSourceDispatch.lean)
now delivers its source path, typed row, binding and take before asking
for reference-count space. For the two target paths,
[CaptureRoom](../blueprint/FirBlueprint/Targets/DispatchCapacity.lean)
checks the live cells referenced in the capture row. At an ordinary
cell reserve one increment per occurrence. The parent is decremented
before the retains, so use that decremented count if the parent
occurs in the row. This case matters on cyclic heaps.

The W6 proof asks for one spare increment on a persistent reference,
even when a partial application joins two rows containing it. The
runtime [skips the update](../Fir/Wasm/Concrete/Runtime.lean#L323-L337).
The [persistent case](../Fir/Wasm/Concrete/OwnershipFrameCorrectness.lean#L2338)
already proves this with no count bound. The
[initial count condition](../blueprint/FirBlueprint/Targets/ClosureRetainCounts.lean)
suffices at every successful prefix. If the entire fold succeeds,
this bound is also necessary for the matcher condition. Split at the
last occurrence of each address to recover the bound. A missing first
reference can make a later full cell unreachable, so necessity does
depend on successful traversal.

For a compiled named transfer, check the older referenced cells in
the caller, before allocation. Each target supplies a representation
of that caller. A heap argument comes from a mapped local, and the
[reverse heap relation](../blueprint/FirBlueprint/Targets/PapEntry.lean)
puts its source cell below the original frontier. The new closure
therefore cannot capture itself. Its allocation, any increment on it
and the receiver allocation leave those earlier cells unchanged.
This argument uses no assumption about unrelated heap cells or
acyclicity of the original heap.

Three obligations remain distinct. The theorem observes a successful
source call. The physical increment on the new closure needs its own
bound. The matcher theorem still asks for static capacity after a
parent decrement even in cases where no retains run. In particular
the bound is sufficient and can be conservative for exclusive or
persistent objects.

The raw tests cover a parent at the count limit and a repeated child
with an erased field between its two occurrences. Both retains can
fit exactly. With one less free increment, the second occurrence
violates the matcher's capacity premise. With a persistent
child the same one spare increment suffices. At the maximum count,
source retention still succeeds but the premise fails.
These boundary states exercise the raw predicates.

[The executable control](../blueprint/Tests/PapSource.lean) creates a
box through the runtime allocator. One variant marks the box persistent
before the call. The caller acquires a second reference and captures
the same argument on either side of an erased slot. In ordinary and
filtered modules the direct transfer leaves the ordinary count at two
and sharing raises it to four. The marked box stays at zero. The test
compares the returned pointer, payload, capture order, parent lifetime
and caller stack suffix.

## Recovering the scalar argument

The [named argument proof](../blueprint/FirBlueprint/Targets/PapForwarded.lean)
works in both directions. An evaluated UInt64 or USize at a given index
corresponds exactly to a read at that position of the same i64 from
a slot other than the newly bound closure. The proof follows the
normalized argument list. An erased operand cannot carry that word.
At the closure binding a previous scalar in the slot would be stale.
Every other successful lookup uses the original caller's representation.

The [numeric prefix](../blueprint/FirBlueprint/Targets/PapNamedPrefix.lean)
therefore takes the source argument observation in place of a physical
slot, instruction, separation proof and old read. The receiver box
still needs the specified UInt64 effect. The lane equivalence does
not allow substituting the two source types. The mixed input regression
swaps them at the call, boxes the UInt64 and returns the USize.

## Direct and retained transfers

The caller either passes its fresh closure or increments it by one
first. The [increment inversion](../blueprint/FirBlueprint/Targets/CountInversion.lean)
recovers the actual continuation in both compiler branches, including
the persistent case that emits no call. The count-prefix proof for
pairs and the final-return proof now use the same inversion.

The [dispatch proof](../blueprint/FirBlueprint/Targets/PapCompiledPrefix.lean)
exposes the take that produced the callback heap. Any ordinary live
scalar box survives that operation with at least its previous count.
This covers both the receiver allocation and the caller's older box.
It does not require the captures to be distinct.

The export regression combines the two ownership cases, the two
returned locals and both filters for arbitrary UInt64 input and stack
suffix. The example computes its own layout and import indices.
A separate execution with a relocated closure checks the parent
and child counts. In the shared case the parent survives and the
child has two references. In the direct case the parent is consumed
and the child has one.

## Ownership through a closure call

[The retain fold](../blueprint/FirBlueprint/Targets/ClosureExactCount.lean)
gives an exact lookup after any successful prefix. A missing key
stays missing, a persistent cell stays unchanged and an ordinary cell
gains one reference per occurrence. Reading the formula backwards
gives the live cell and count bound needed for the next increment.

[The take](../blueprint/FirBlueprint/Targets/ClosureTakeFrame.lean)
identifies which operation ran. A persistent parent needs no writes.
The last owner transfers the captures and leaves a dead parent.
A shared parent loses one reference before its children are retained,
even when it occurs among them. All three branches preserve the
allocation cursor, globals, world and trace. This gives the frame for
the return proof and the world and trace equalities for internal calls.
For a fresh parent, absence from the captures gives multiplicity zero.
The compiled call and projection proofs use this specialization.

[The success criterion](../blueprint/FirBlueprint/Targets/ClosureApplicationTotal.lean)
separates taking a live closure from using its captures. A persistent
parent or one ordinary owner transfers the row without checking it. A
shared ordinary parent needs every heap reference live. Zero ordinary
owners fault. Both directions follow from the exact success criterion
for the retain fold. In particular, repeating a dead address cannot
turn a failed scan into a successful one.

[The decoder](../blueprint/FirBlueprint/Targets/ClosureAddresses.lean)
for a live closure relates every stored capture to its physical slot.
A captured heap address therefore has a mapping and a cell below the
allocation cursor. The cell can already be dead. A missing cell at the
cursor, as in the raw transfer example, is impossible in this relation.
Generated dispatch combines this fact with the bound on new operands.
The strict call returns the bound on the whole row and a successful
exclusive take of the enlarged closure. This holds for a receiver in
any caller local.

The counted strict call and projection derive absence of the fresh
parent from evaluation in a represented environment. They need capture
liveness only if the owner count exceeds one. Count bounds remain
separate. The W6 refinement lemma
[`LiveHeapRel.takeClosureApplication_refines`](../Fir/Wasm/Concrete/ClosureApplicationCorrectness.lean)
assumes capacity even on a transfer. The
[host](../Fir/Wasm/Concrete/ClosureRuntime.lean) skips the retain loop
on that path.

The formula describes the first matching key, even on heaps with
duplicates. A claim about every entry in the underlying list still
needs its own argument. The raw tests also cover a dead first match
and a source count exceeding the Wasm representation.

[Dispatch](../blueprint/FirBlueprint/Targets/DispatchCapacity.lean)
requires headroom only at addresses in the resolved capture row.
The check credits the parent decrement. It charges each ordinary
occurrence, and one free increment for a persistent cell because the
W6 proof checks the same count each time. With a successful retain
fold the corresponding static bound is also necessary for the
[concrete capacity predicate](../blueprint/FirBlueprint/Targets/ClosureRetainCounts.lean).
A failed prefix can make a later check unreachable.

[Fresh allocation](../blueprint/FirBlueprint/Targets/PapFreshCaptures.lean)
and subsequent count edits to the new closure preserve the initial
capture evidence. A compiled block can supply it before allocation.
The [heap representation lemma](../blueprint/FirBlueprint/Targets/UnifiedLiveCount.lean)
still rules out a refined return with an overflowing live count.

The executable check repeats a pointer on both sides of an erased
slot. It also adds a distinct ordinary box to the same row. For a
shared take, the repeated ordinary count grows from two to four and
the new box goes from one to two. A repeated persistent pointer
stays at zero while the ordinary box still gains a reference.

### When the result is another closure

Consider a freshly allocated ordinary closure followed by edits to
its reference count and a call with too few arguments. The next
allocation holds both rows. [The initial tests](../blueprint/FirBlueprint/Targets/EnlargedRoom.lean)
answer two separate questions. `EnlargedLive` says every capture in the
new row is live. `EnlargedCounts` says the live cells have room for the
increments charged by `CaptureRoom`, taking earlier retains into account.
The original `EnlargedRoom` is equivalent to their conjunction.

The count test exactly characterizes this static bound. The underlying
W6 capacity predicate checks only positions reachable by a successful
retain prefix. If a dead reference precedes a full live cell, the
static bound still checks the full cell. The ordered predicate never
reaches it. This distinction matters on transfers that skip the scan.

For an ordinary address occurring twice in the first row and once in
the second, the static bound charges five increments on a shared first
take and three on an exclusive one. The
[count-limit tests](../blueprint/Tests/EnlargedClosure.lean) arrange
for that child to reach the largest 32-bit count before the second
call. An exclusive second take succeeds. A shared second take adds
three to the unbounded source count and traps on the first host
increment. The proof excludes this overflow.

The supplied arguments may also mention the first closure. To guarantee a live combined row it must then survive
the first take. The immediate exclusive take of the enlarged closure
still succeeds if the first closure died. Sharing the enlarged closure
before taking it makes the dead address observable.

At [export entry](../blueprint/FirBlueprint/Targets/CompiledPapRcReturn.lean)
there are no older heap cells. The return and an immediate exclusive
source take need no extra premise. If the supplied arguments include
the first closure, its survival exactly decides whether the row is
live. For a subsequent host match, check its count only if it survives.
The match produces a related snapshot and preserves the reserve even
if the parent is dead. The snapshot records a pointer. Reading through
it is a separate operation.
The theorem starts from a supported export built by ordinary lowering.

[The self-argument control](../blueprint/FirBlueprint/Targets/ShortCallControl.lean)
proves both cases for arbitrary immediate inputs and caller suffixes.
Without an increment the parent dies and the program takes seven source
steps. With one increment the parent survives and it takes eight. Both
checked exports return the enlarged closure and match it. These programs
are hand-built LCNF. Upstream production is a separate question.

The [checked entry theorem](../blueprint/FirBlueprint/Targets/CheckedUnderapplicationReturn.lean)
derives this export from a successful ordinary compilation and safe
closure flow. The caller has nonempty related inputs, a known partial
application, a valid schedule of count edits and a nonempty call. Both
bindings have general object kind. The caller declares its own result
kind. The returned closure meets that kind exactly when the export
does not require a tag. The call leaves
at least one parameter unsupplied. The remaining parameter kinds and
callback result need no additional restriction. The callback never runs.

The [ordinary pipeline](../blueprint/FirBlueprint/Targets/PipelineExport.lean)
selects the generated declaration and builds its supported export from that
row. They share the exact function and effective result kind. The context
contains the function bindings and program cache, with no joins or closure
filter. The [named entry](../blueprint/FirBlueprint/Targets/NamedGenerated.lean)
recovers the same evidence from a successful checked compilation.
Both the short call and the saturated projection use it to turn the bound
parameters and related inputs into the caller's initial local frame.

The [projection proof](../blueprint/FirBlueprint/Targets/CompiledPapRcProjectionReturn.lean)
also takes a prepared frame and the physical argument count at any store
representing the empty runtime. Given a supported export and related
inputs, the [index equation](../blueprint/FirBlueprint/Targets/ApplyCallerInput.lean)
still constructs that frame. The index includes the imports. To see why
the actual function matters, the [projection controls](../blueprint/Tests/ClosureProjection.lean)
compile two exports with identical instructions and different arities.
One consumes a single argument. The other consumes two. The remaining
caller stack distinguishes them in either declaration order, both with
and without an imported function.

The [common operand proof](../blueprint/FirBlueprint/Targets/ObjectCallOperands.lean)
allows mixed inputs. Before the closure is bound, each fixed argument
at a void parameter must have erased kind. A literal or an erased input
works. A live object does not. This matters even if the emitted word
is zero because the source stores the actual value in the closure.
The proof derives that value from the typed parameter environment.

[Coverage of the locals](../blueprint/FirBlueprint/Targets/PipelineValues.lean)
separates finding a value from using it at the required kind.
Binding the parameters covers the first table. Each new binding extends
coverage, including repeated names. The same rule reads a classified
row after any number of such extensions. Both checked callers still
require an empty initial source runtime. That is where they specialize
the receiver to location zero.

The [self-application test](../blueprint/Tests/EnlargedClosure.lean)
also starts with a live box at source location zero. The closure
passes itself to the first call. Its address must be the new one.
Successful calls check the snapshot. The fault case checks the
address of the dead closure. Both paths leave the old box intact.
Successful operand lookup alone gives
no guarantee that a pointer remains live after a reference count edit.

[Checked locals](../blueprint/FirBlueprint/Targets/PipelineOperands.lean)
carry the current validator table through each binding and count edit.
The original table determines the argument kinds. Inserting the
result gives the next table. This derives argument compilation
directly, even for an empty row. Capture compilation still uses the
first adapted instruction sequence because void fields can change
the stored kinds.

An empty argument row on a local copies the value. The
[copy control](../blueprint/Tests/ClosureProjection.lean) returns
the closure or calls the copy with a high-bit scalar. Both allocate
just one closure. Only the nonempty call consumes it. The execution
proofs for underapplication and saturation still require a nonempty
call, even though their common operand proof accepts either case.

The compiler checks the fixed row for ABI compatibility. Only
object kinds can disagree with the direction required by the proof.
For each precise object receiver the actual kind must agree. A tagged
input therefore works at a tagged parameter. A general object input
can still compile there, but the declaration alone cannot establish
the stronger relation. Empty initial heaps still preclude related
inputs requiring a heap address.

After the closure is bound, the supplied arguments must refine the
parameter interval starting at the actual capture count. A match at
another offset would be insufficient. The comparisons in `CallRowFits`
are conditional on successful source lookups. Validation provides
these lookups. Normalizing the operands at void slots preserves their
kinds and recovers the emitted capture descriptor. No separate
assumption about emitted instructions is needed.

For a [saturated projection](../blueprint/FirBlueprint/Targets/CheckedProjectionReturn.lean),
the combined rows cover all parameters. Either row can supply the
selected result. The compiler's effective result kind refines the
callback's declared result kind, which must refine the call kind.
Object results use the general object kind at the call. A scalar keeps
its exact kind. These rules apply at the initial store and after
[input preparation](../blueprint/FirBlueprint/Targets/PreparedProjection.lean).
The prepared store must still represent an empty source runtime. The
caller can read every input tag and any tagged result after the call.

The [projection controls](../blueprint/Tests/ClosureProjection.lean) put
a UInt64 with its high bit set in either row, then return each parameter
in turn. A tag in either row can have a more precise kind than the callback's
declared result. Both lowerings must preserve the caller's stack and
the parent count. The general object pair is still a special case.

For the shorter call, the source threshold is seven steps plus the
number of edits. To check that the returned word can be matched again,
count occurrences of the binder in the supplied arguments. If this
count is positive, require at least two owners before the take and room
below the 32-bit limit for all occurrences after subtracting one owner.

The [export controls](../blueprint/Tests/ClosureRc.lean) include a callback
with an unreachable body and one that takes and returns a final UInt64.
The latter leaves that parameter unsupplied. Other cases move a UInt64
with its high bit set between a capture and a supplied argument. They
check its full value and the order of the two lanes after a match, with
both shared and exclusive parents. The controls check the source fuel
threshold, the physical captures and a follow-up match on the word
returned by each lowering. At a void parameter the controls check
both a literal and a variable of erased kind. They also show that a
variable of general object kind fails the source condition.

A [fixed program](../blueprint/FirBlueprint/Targets/ShortCallControl.lean)
also instantiates the theorem in Lean. Its callback has an unreachable
body. The caller captures its first input, increments the parent count,
then passes the parent as an argument to itself. Evaluation verifies
the compilation once. For every pair of representable immediate inputs
and every provider, the export returns a word accepted by the next
match. The source captures the first input and the parent. This is a
non-vacuity check for the short call theorem.

The [two-call control](../blueprint/Tests/EnlargedClosure.lean) passes a
closure as its own argument in hand-built LCNF. Both ordinary and
filtered lowering agree with the interpreter. With one owner the
first closure dies. An exclusive second call can return its dead
address. A shared second call faults while retaining it. An increment
before the first call restores a live return in both cases. These
controls make no claim about what Lean itself emits.

A [strict application](../blueprint/FirBlueprint/Targets/CompiledUnderapplicationStep.lean)
can start at any closure local. A successful take determines the live
parent, target and captures for both this step and a saturated projection.
Three source transitions bind the enlarged closure without disturbing
surrounding joins or frames. On the target side the rule consumes the
actual argument code, local write and adapted continuation. The
[immediate two-let rule](../blueprint/FirBlueprint/Targets/CompiledPapCall.lean)
also covers arbitrary target code after the bindings. Its exclusive
take needs no liveness hypothesis for the captured addresses. The
concrete matcher still requires count headroom for live references.

A [three-call test](../blueprint/Tests/EnlargedClosure.lean) starts with
an erased field and adds a scalar, the original closure and another
scalar in turn. If the first call released the original, the third
call can still transfer its pointer exclusively. A shared third call
faults when it tries to retain that pointer. Keeping the original live
makes both paths succeed. The interpreter and both lowerings agree on
these hand-built programs.

The [single argument rule](../blueprint/FirBlueprint/Targets/LocalArgument.lean)
reads the ABI kind from the resolved local. The pair example uses it
for both the capture and the supplied argument, and both dispatcher
policies use the same application equation.

The [two-call proof](../blueprint/FirBlueprint/Targets/CompiledPapRcReapply.lean)
covers an adapted block in a supported function. Its source execution
starts and ends with empty join and frame stacks. Its first call
underapplies the closure. Its second call saturates the result and
projects a parameter. Each call can follow a checked count schedule
on its own closure. All captured addresses predate the second allocation,
so edits to the new parent preserve the room and liveness of its
captures. An empty second schedule gives immediate application.

A shared receiver retains its captures. A sole owner transfers them.
The [two-call condition](../blueprint/FirBlueprint/Targets/EnlargedRoom.lean)
therefore asks for live references in the original row when the first
receiver is shared, and in the enlarged row when the second is shared.
The static count bounds for the generated match still apply in both
cases. Since the initial captures predate the first allocation, adding
unconditional survival recovers exactly the original joint budget.
The exact final lookup equations show that the combined row
stays live precisely when all older references in it start live and
any first parent in it survives.

The [checked entry proof](../blueprint/FirBlueprint/Targets/CheckedReapplyReturn.lean)
starts with ordinary compilation and safe closure flow. The first
binder has kind `tobject`. The second may be `object` or `tobject`.
After both bindings, use the validator's local table to compile and
read the final row. It must refine the actual callback parameters
starting after both earlier rows. No prior heap addresses exist at
entry. Counting references to the first binder in the first call
therefore gives the entire liveness and count test. The wider block
theorem remains available for nonempty initial heaps.

The [self-application test](../blueprint/Tests/EnlargedClosure.lean)
uses this entry proof for every `UInt64` input, provider and caller
suffix. The hand-built LCNF returns the address of the first closure.
With two exclusive calls it is already dead at return. The exact fuel
threshold is eleven. With two shared calls the schedules add four steps. The
first parent has count two and the second has count one at return.
Both results satisfy the declared `tobject` return condition.

The [compiler tests](../blueprint/Tests/CapturedClosureEntry.lean)
also exercise five two-stage applications from Lean's final LCNF.
They project each of the three arguments and include erased slots and
a shared second receiver. The two calls occur in separate functions.
The tests replay the actual closure shape passed at each named call
and check each receiving body with that information. The program-level
flow check starts each declaration with an empty table. Successful
compilation and these local checks alone do not establish the flow
premise for a named export.

For example, let the first call pass its only receiver as an argument.
The enlarged closure can store that released pointer. A second call
with one owner can project it. A shared second call would try to
retain it and fail. The export theorem covers the first execution.
A physical representation alone gives no guarantee that a subsequent
dereference succeeds.

The first result-slot write preserves the caller width. The
[same projection step](../blueprint/FirBlueprint/Targets/CompiledProjectionStep.lean)
handles the initial and enlarged closures. The selected parameter
ranges over the original captures and both argument rows. The
source takes eight steps plus both count schedules. The result
includes exact lookups for both parents and all older addresses.
The Wasm proof transports the continuation through ordinary supported
lowering.

The [named export theorem](../blueprint/FirBlueprint/Targets/CompiledPapRcReapplyReturn.lean)
starts with related arguments and a store representing the initial
runtime, which may already contain objects. The export body starts
at the PAP. The source needs eleven units of fuel plus both schedules.
Below that threshold it runs out of fuel. Otherwise it returns the
selected argument. Wasm returns its physical representation and
preserves any caller stack suffix. This proof and the one-call
exports share the [entry fuel](../blueprint/FirBlueprint/Targets/ApplyEntryFuel.lean)
and [return](../blueprint/FirBlueprint/Targets/ApplyExport.lean) rules.

All three return paths use the same positive-arity
[named invocation](../blueprint/FirBlueprint/Targets/NamedFirstStep.lean).
Binding determines the arity, so this also covers nonempty actuals
without an extra size assumption. A nullary entry can observe the
global cache or leave a cache frame and is outside this argument.

[SourceFuel](../blueprint/FirBlueprint/Targets/SourceFuel.lean) supplies
the cutoff for every interpreter path. Stopping after any prefix gives
the full machine state from which the remaining steps reach the original
endpoint. Inspecting a terminal state costs one more unit, including
when it reports a fault. The [resumption checks](../blueprint/Tests/ClosureRc.lean)
split real calls at every earlier budget and compare the complete observation.

The one-call and two-call exports recover the destinations of the
partial application and each call from the
[generated local layout](../blueprint/FirBlueprint/Targets/PipelineSlots.lean).
Count operations leave the local kinds unchanged. The residual layout
after the first call supplies the destination of the second, even when
a second sequence of count operations separates the two calls.
The arbitrary block rules still accept their own local context.

This statement assumes a supported export at the corresponding
adapted index, a selected callback and compatible operand, ABI,
ownership and allocation facts. The handle requires ordinary lowering.
A successful filtered execution alone cannot supply it.

A [direct parameter return](../blueprint/FirBlueprint/Targets/ReturnCodeWP.lean)
reads just one local. The generated row still carries the program's
actual lazy cache table. For the [callee proof](../blueprint/FirBlueprint/Targets/ReturnProjectionCallee.lean)
use its local bindings with the caller's table. The lookup is identical
and the contexts agree on both the program and the cache. Thus a caller
no longer needs to prove a separate cache equation for a projection.
Calls that read a lazy constant still need the right cache slot.

The [projection tests](../blueprint/Tests/ClosureProjection.lean) include a
module with a separate export that reads a lazy 64-bit constant. A
projection runs before or after initialization, on both lowerings.
The tests inspect both Wasm globals and the host slot, then read the
constant again.

A second control uses three distinct boxes with equal payloads. The
first appears twice around an erased slot and again in the next row.
Returning a parameter from each row tests the actual address. An
earlier dispatch in declaration order forces filtered lowering to
change the numeric target. The original auxiliary function calls an
unknown closure parameter. Its module lowers and runs but fails the
static closure flow check. The prepared variant creates an auxiliary
closure locally, so the whole program passes the check and still moves
the target. For both lowerings the test checks the three symbolic
destinations, their numeric slots and the corresponding Wasm writes.
It also checks the exact source fuel threshold and both parents' counts.
Preparing two extra owners in the initial state moves an increment out of
the entry body and lowers the threshold by one.
Both forms run with ordinary and persistent boxes. A scalar control
reverses a balanced pair of edits. Releasing the sole owner first
invalidates the address and the following increment fails in both models.

### What crosses a named call

The test also compiles two callers together, sharing one copy of each
helper. Both pass a closure to `grow`, which supplies the middle argument
and passes the new closure to `applyU` for the final application.

| Caller on inputs `a b c` | Target | Fixed at `grow` | Fixed at `applyU` | Result |
| --- | --- | --- | --- | --- |
| `right3` | `right` | 1 of 3 | 2 of 3 | `c` |
| `erased3` | `skip` | 3 of 5 | 4 of 5 | `a` |

The two erased proof arguments to `skip` occupy positions in the row.
Each helper can use the same bound on the number of arguments it supplies
for both callers. Choosing one target or capture layout for the helper
would lose the distinction that determines the result. The test follows
each actual operand and checks both dispatches in the ordinary module and
after early and late target filtering.

The [flow checker](../Fir/Wasm/WellFormed.lean) tracks local bindings.
`closureFlowSafeProgram` starts every code body with an empty table.
An incoming parameter therefore has no known shape, even if this
particular caller just built the closure. The runtime still receives
the closure. The missing information is in the analysis of the callee.

[Checked compilation](../blueprint/FirBlueprint/Targets/UnifiedFragmentAcceptance.lean)
supplies the four equations for lowering, validation, adaptation and
resolution. Successful lowering checks declarations and reuse capacity.
[Parameter and result classification](../blueprint/FirBlueprint/Targets/InputStatic.lean)
use the selected declaration's check. Lowering and adaptation identify
the [generated row and export index](../blueprint/FirBlueprint/Targets/PipelineExport.lean)
at the requested name. For a positive-arity call,
[row_entry](../blueprint/FirBlueprint/Targets/NamedChecked.lean) uses
that row and the invocation's argument, runtime, cache, ownership,
primitive and space evidence to establish the first source step and
the target frame. The next use of a closure is a separate obligation.

The full supported export stores `WasmSupported` in its
`programSupported` field. After lowering,
[the remaining condition](../integration/talos/FirTalos/ConcreteSourceValidation.lean)
is `closureFlowSafeProgram program = true`. One incoming shape can
justify one call. A claim about every entry must also account for
other callers and independently exported helpers.

### Which kind does the caller promise?

The last closure call can write a general object local even when the
export promises a tag. Both use one Wasm word. To obtain the public
return condition, first identify the exact final store and stack.
For a related runtime, a clear failure channel and a word already
representing the source value, the remaining obligation is precisely
`SemanticValueAtAbi` at the export's result kind. The two implications
in [ExportResult](../blueprint/FirBlueprint/Targets/ExportResult.lean)
allow the existing witness and word to be reused.

For example, capture a tag, extend the closure with a second argument
and project the capture on the third. The
[execution test](../blueprint/Tests/ClosureProjection.lean) checks
the general and tagged exports. They preserve the same caller suffix.
A tag cannot satisfy the heap object return condition, regardless of
the final store. This is the
[admission distinction](../bugs/FIR-BUG-wasm-none-return-admission-refinement-direction.md)
between compatible local and result kinds and a source value known to
inhabit the promised kind.

The [pair invocation](../blueprint/FirBlueprint/Targets/PairScheduleExport.lean)
covers both projections for every balanced schedule, checked compilation
with an admissible import count, encodable immediate inputs, provider
and caller suffix. Specializing it to an increment and a decrement
recovers the fuel-ten example.

The [terminal return proof](../blueprint/FirBlueprint/Targets/TerminalReturn.lean)
uses the validation table after the call to identify the returned slot.
The compiler checks this slot against the effective function result.
That result refines the declaration. Together these give compatibility
between the slot and the declared result, even if the two kinds differ.

For a [prepared projection](../blueprint/FirBlueprint/Targets/PreparedProjection.lean)
this settles scalar results and the general object kind. A heap-only
result requires the selected value to be a heap reference. A tag-only
result requires a tag. Both directions hold for every caller stack suffix.
For a [strict underapplication](../blueprint/FirBlueprint/Targets/CheckedUnderapplicationReturn.lean)
the result is always a newly allocated closure. The public condition
therefore holds exactly when the export does not promise a tag. The
[execution controls](../blueprint/Tests/ClosureRc.lean) keep the call
slot general and check both general and heap-only exports.

A [projection](../blueprint/FirBlueprint/Targets/ProjectedValue.lean)
also carries the kind found in the callee's parameter table. The callee
already receives a typed argument at that position. Storing the word in
a general object slot leaves this fact intact. If the parameter kind
refines the declared result, the prepared projection satisfies the public
condition for every caller suffix. The [two-call proof](../blueprint/FirBlueprint/Targets/CompiledPapRcReapplyReturn.lean)
uses the same argument for the effective result of a generated export.

This comparison is sufficient. A general object parameter can still
receive a tag. The [projection controls](../blueprint/Tests/ClosureProjection.lean)
vary the two kinds independently and check the returned tag even when
the parameter alone cannot establish the promised shape.

## Reproduction and limits

Run `make blueprint-targets` from the repository root to build the
proof dependencies, audit the axioms and run the
[closure regressions](../blueprint/README.md#fir-authoring-and-review).
The [Makefile](../Makefile) lists the same tests that CI runs.

After that build, use the FIR cache environment in `blueprint/` to
repeat one test or inspect the erasure counterexamples independently.

```sh
lake env lean Tests/ClosureRc.lean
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
