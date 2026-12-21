# Types and ownership across named closure calls

Consider a caller that makes a partial application (PAP), passes it to
a named function and waits for the result. The receiving function boxes
a word and calls the closure. The compiler sees a general object at the
receiver's parameter. The caller knows which function, captured arguments
and remaining arity that object represents.

[The Blueprint chapter](../blueprint/FirBlueprint/Chapters/ClosureTargets.lean)
follows this information from source operands to callback entry.
The [export test](../blueprint/Tests/PapSource.lean) continues through
both saved bindings. Its callback projects a captured box. Its receiver
can return that box or the one it just allocated. Both contain the same
number, so comparing payloads alone would miss a wrong return slot.

## Read the proof by its inputs

| Starting information | Result | Where to look |
| --- | --- | --- |
| Caller inputs, producer steps and typed capture | Live closure at a fresh address | [`Capture.allocate`](../blueprint/FirBlueprint/Targets/PapCaptureTyping.lean) |
| Named bind, successful take and compatible remaining operands | Actual callback, complete parameter row and saved receiver | [`NamedHop.invokeSaturated`](../blueprint/FirBlueprint/Targets/PapNamedTransfer.lean) |
| Lowered caller, related invocation and a receiver starting with a UInt64 box | Physical prefix and adapted remainders of both functions | [`NamedHop.realize`](../blueprint/FirBlueprint/Targets/PapRealization.lean) |
| Hygienic receiver, compiled call and evaluated arguments | Call site with the same closure and values | [`NamedHop.adaptedSite`](../blueprint/FirBlueprint/Targets/PapEvaluatedDispatch.lean) |
| Covering filter, matching instruction sequence and resources | Chosen arm, loaded captures and conditional callback entry | [`compiled_dispatch`](../blueprint/FirBlueprint/Targets/PapCompiledPrefix.lean) |
| Projecting callback and a receiver returning a known local | Restored caller at its next instruction | [`project` and `tailFocus`](../blueprint/FirBlueprint/Targets/PapProjectionReturn.lean) |

### Source operands

A `tobject` can carry a pointer or an immediate tag. The
[Lean capture test](../blueprint/Tests/CapturedClosureEntry.lean)
includes a UInt64 projection whose boxed local has that general kind,
while the wrapper needs a heap object. Check the operation that produced
the local. In FIR a UInt64 box allocates. For a type that also permits
tags, the result of the actual step decides which refinement applies.

[`SourceEntry`](../blueprint/FirBlueprint/Targets/PapCaptureTyping.lean) starts with a declaration's
effective parameter kinds and the actual bind.
[`OperandSteps`](../blueprint/FirBlueprint/Targets/PapOperandTyping.lean) records the lets that have
executed. New bindings take precedence, including when a name is reused.
Both modes handle scalar boxes, immediate constructors and supported
literals. The caller's `.data` mode also admits allocating constructors.
The receiver's `.boxes` mode lets the replay proof account for every
allocation as a scalar box.

Check each argument in order against the corresponding formal.
A more precise actual kind can satisfy a wider formal. Reversing that
test would let a tag pass as a heap address. The
[evaluated row](../blueprint/FirBlueprint/Targets/EvaluatedArguments.lean) also records void positions.
At a void formal the value must be erased. The compiler may emit a zero
where the raw argument code would read a local. The
[normalization proof](../blueprint/FirBlueprint/Targets/PapVoidOperands.lean) uses the semantic value
to justify the emitted code.

[`ErasureProbe`](../blueprint/Tests/ErasureProbe.lean) shows why this
matters. A hand-built program can smuggle a live pointer through a void
slot and change an observable sharing bit. The
[void operand](../bugs/FIR-BUG-wasm-none-observable-void-operand.md)
and [checked decrement](../bugs/FIR-BUG-wasm-none-erased-projection-checked-dec.md)
examples pass the initial support check and fail the stronger unified
check. They do not establish what Lean emits.

### Which closure crosses the boundary?

`Capture.allocate` accepts any proper prefix, including an empty one.
It gives the allocating step, a live payload and a typed captured row.
[`NamedHop`](../blueprint/FirBlueprint/Targets/PapNamedTransfer.lean) follows that reference through a
specified argument position in a named call. The caller may increment
the closure before passing it. Distinct receiver parameters and an
unshadowed selected parameter identify the same address after the bind
and the receiver's producer steps.

There are three ways to use the source argument.

- Given an observed push and entry with the expected frames,
  [`NamedHop.enter`](../blueprint/FirBlueprint/Targets/PapNamedTransfer.lean) recovers the typed row.
  [Saturation](../blueprint/FirBlueprint/Targets/CallSaturation.lean) follows from control and stack.
- Given a successful take, a compatible complete suffix of nonempty
  arguments and an internal callback, `NamedHop.invokeSaturated`
  constructs both transitions. It identifies the function and captured
  values, then binds the captures followed by the supplied arguments.
  This source rule admits a further receiver-side increment.
- For a shorter nonempty suffix, supply the local flow check and
  a successful take to
  [`NamedHop.underapply_of_flow`](../blueprint/FirBlueprint/Targets/PapNamedTransfer.lean).
  The result is another live closure. The check on the continuation of
  this call remains in force.

The [evaluated dispatch proof](../blueprint/FirBlueprint/Targets/PapEvaluatedDispatch.lean) derives
lookup coverage from the bind and producer steps. Hygiene rules out
shadowing the selected parameter. Successful evaluation ensures that every
actual argument has a kind. Refinement against the missing parameters and
the receiver's declared locals still needs checking. For direct use
after the receiver prefix, the proof derives a successful take from
capture liveness and supplies it to `invokeSaturated`.

## What must fit before allocation?

Keep three questions separate.

1. **Can the source take the closure?** A sole owner transfers the
   captures. Sharing a fresh closure through a positive increment
   requires its heap captures to be live when retained.
   [`Capture.live_of_inputs`](../blueprint/FirBlueprint/Targets/PapCaptureTyping.lean) reduces the
   liveness check to unshadowed entry variables actually captured.
   A fresh producer supplies its own live cell. A direct transfer or
   zero increment requires no liveness proof about the entry arguments.
2. **Can the physical counts fit?** Check the increment of the parent
   separately. For a captured live cell below the initial frontier,
   [`InitialCaptureRoom`](../blueprint/FirBlueprint/Targets/PapCaptureCounts.lean) checks
   `rc + demand < 2^32`. Each occurrence of an ordinary pointer costs
   one, even if two different variables alias it. A persistent pointer
   needs one spare increment for the current W6 premise, although the
   runtime leaves its count alone. `inheritedOperands` computes the
   relevant row from caller inputs. Fresh cells start at one, so the
   arity bound covers every occurrence. For a repeated child with room
   for only one increment, an exclusive source take can still succeed
   even when the uniform W6 premise fails.
3. **Can the allocations fit?** Charge the closure layout, including
   erased positions, and the receiver box. Charge the initial caller
   box separately. [`NumericHop.reserve`](../blueprint/FirBlueprint/Targets/PapNamedPrefix.lean)
   preserves unspent address space through dispatch. This is a lower
   bound on remaining address space. It says nothing about how much
   linear memory the host has committed.

The [count and allocation controls](../blueprint/Tests/PapSource.lean)
exercise repeated children, shadowing, persistent counts and an exact
allocation boundary. The two UInt64 boxes cost 40 bytes each. The closure
with one erased slot and one pointer costs 48. `shortByOneSlot` starts
with a valid symbolic frontier and 120 bytes left. The first box and
closure fit. The second box overshoots by eight bytes.

## From a named call to a numeric execution

[`HopStart`](../blueprint/FirBlueprint/Targets/PapNamedPrefix.lean) fixes the adapted module, resolved
hosts, installed dispatch and descriptor tables, caller layout, store,
locals and refinement witness before the PAP. Its state relation ties
the physical arguments to the source. For a caller beginning with a
UInt64 box, [`boxUInt64Prologue`](../blueprint/FirBlueprint/Targets/PapBoxPrologue.lean) supplies the
initial write and the extended witness.

[`NamedHop.realize`](../blueprint/FirBlueprint/Targets/PapRealization.lean) takes the lowering equation,
unique declaration names, adapted caller code, frame alignment, bounds
on imports and arity, allocation space and the receiver's first box
with its actual scalar input. It constructs `HopRows`, hence a
`NumericHop`. The [caller code](../blueprint/FirBlueprint/Targets/PapCallerCode.lean) determines the
capture sequence, optional count operation, named arguments, result
write and remaining code. [Installed IDs](../blueprint/FirBlueprint/Targets/PapInstalledIds.lean)
come from the PAP import. The [receiver code](../blueprint/FirBlueprint/Targets/PapReceiverCode.lean)
determines the function, scalar read, box import, destination and
adapted remainder. An i64 slot alone cannot distinguish USize from
UInt64. The source lookup fixes which operation is justified.

[`NamedHop.adaptedSite`](../blueprint/FirBlueprint/Targets/PapEvaluatedDispatch.lean) recovers the
indirect call from the adapted receiver and evaluated arguments.
`NamedHop.dispatch_of_evaluated` supplies a single source execution and a
conditional target path for every [covering filter](../blueprint/FirBlueprint/Targets/OriginCoverage.lean).
Ordinary lowering always meets the coverage condition. A filter must
keep every syntactic PAP target. Use each module's own function indices,
instructions and layout.

For that path, exhibit the actual dispatcher in the receiver body,
its result slot and its surrounding code.
[`NumericHop.reach`](../blueprint/FirBlueprint/Targets/PapNamedPrefix.lean) runs the caller and receiver
prefixes. The [matched arm](../blueprint/FirBlueprint/Targets/PapCompiledPrefix.lean) loads the captured
row from the same snapshot, keeping the saved caller and witness.
[`readsBoxInputs`](../blueprint/FirBlueprint/Targets/PapSuppliedOperands.lean) requires each supplied
operand to be erased or read the fresh object at the receiver's box
destination. With a single allocation and the box binding still in
scope at that destination, evaluate the row using just this binding.
`readsBoxInputs.singleton_iff` proves that success is equivalent to
the full evaluation giving the same values and the slot check passing.
This covers repeated reads and erased slots. The proof runs the supplied
instructions and enters the callback. Other operands can still use the
earlier capture boundary. The
[store-level theorem](../blueprint/FirBlueprint/Targets/PapReceiverStores.lean) remains available for
broader replay hypotheses.

## Returning through two bindings

The [projection proof](../blueprint/FirBlueprint/Targets/PapProjectionReturn.lean) follows a callback
returning a parameter. The dispatch labels unwind and the receiver gets
its callback result. For a receiver returning a local, `NumericHop.tailFocus`
then takes two source steps and six target steps to the caller's adapted
continuation. It establishes a code focus and preserves the caller's
value stack. If the result binder leaves the closure binder visible,
both sides still record the original address. A
[header read](../blueprint/FirBlueprint/Targets/PapCompiledPrefix.lean) distinguishes a surviving parent
from a dead one. The [sharing observation](../blueprint/FirBlueprint/Targets/PapSharing.lean) inspects
the returned child's count in this store.

[`PapSource`](../blueprint/Tests/PapSource.lean) connects these results
for every UInt64 input, direct or retained transfer, either receiver
return slot and ordinary or early-filtered lowering. `checksReturn`
admits arbitrary surrounding frames and stack suffixes. Returning from
the caller costs two additional target steps. `checkExport` uses the
real export with sufficient fuel, preserves the stack suffix, checks
the failure channel and decodes the final box. The sharing check is
a host observation at an intermediate store. The program itself returns
a box.

The export test still specializes the receiver's local layout and
checks its two possible return slots. The next step is to compose
[dispatch and return](../blueprint/FirBlueprint/Targets/PapReceiverCode.lean)
with the box rule for arbitrary generated layouts, keeping the caller
continuation arbitrary. To use the resulting code focus in the general
return theorem we also need a validated outcome,
supported frame stack, cache and capacity facts, and agreement with
source validation. [Whole-program flow](#what-crosses-a-named-call) and
the [argument kinds used for admission](../blueprint/FirBlueprint/Targets/CallRefinement.lean) are
separate obligations.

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
read the caller's producer steps, PAP and named argument from Lean's final
LCNF. `namedTransfer?` constructs evidence for the selected parameter.
`firstCall?` checks for a saturated application within a bounded prefix.
A failed search can also mean the control shape is outside that prefix.
In the `Owned` cases, `predict?` also computes whether the captured pair
will be shared. Even when the second call consumes the last
reference to the closure, the first result can still alias the pair.

These are elaboration-time checks on samples and separate executions
in the FIR and Talos interpreters. The [export proof](#returning-through-two-bindings)
instantiates the physical path on hand-written LCNF. Establishing it
directly for a Lean capture remains open.

The tests include five two-stage applications.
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
lake env lean Tests/PapSource.lean
lake env lean Tests/CapturedClosureEntry.lean
lake env lean Tests/ClosureRc.lean
# Independent diagnostic for the erasure cards
lake env lean Tests/ErasureProbe.lean
```

[PapSource](../blueprint/Tests/PapSource.lean) places the closure at
parameter index one. It captures an erased slot and the caller's box.
Using a variable for that erased slot exercises distinct raw and partial
instructions.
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
