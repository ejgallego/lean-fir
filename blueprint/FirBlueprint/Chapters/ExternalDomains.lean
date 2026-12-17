import Verso
import VersoManual
import VersoBlueprint
import FirBlueprint.Chapters.W6
import FirBlueprint.Targets.UnpaidUniversal
import FirBlueprint.Targets.TaggedCallsPromotion

open Verso.Genre Verso.Genre.Manual Informal
open Verso.Genre.Manual.InlineLean

#doc (Manual) "External contracts and request domains" =>
%%%
tag := "external-domains"
%%%

This chapter records the external-contract proposal and its request domains.
Interfaces and the checked Nat slice were reviewed at FIR `b83df9155`; the
Int and rejecting-implementation probes were checked at `471d0fc9f`.
The global
{bpref "external-spec"}[] remains a hole. Describing a candidate clause does
not make it the adopted specification.

# Three questions and their consumers

{bpref "external-spec"}[] describes what a primitive does.
{bpref "external-realization"}[] asks whether a named intended implementation
provides that behavior on a meaningful domain.
{bpref "external-admission"}[] derives the compiler-side facts needed to
simulate a successful contracted call. These are different obligations.

{name Fir.LeanIR.Impure.ExternalSpec}`ExternalSpec` relates a request, incoming runtime and complete response.
The request contains the name, parameter types, result type and argument values.
The response contains the returned value, heap, next allocation location and
world. {name Fir.LeanIR.Impure.resumeExternal}`resumeExternal` adds the external event to the interpreter trace;
the response neither supplies nor replaces that trace. The contract uses the
runtime of the staged waiting state at which the implementation is called.

A source clause should state the operation's arithmetic or effect, not merely
that its response has some admissible shape. The pure admission constructors
accept an existential result value; their shape/cost equations alone do not
say that a call named {name}`Nat.add` adds its operands.

# The checked Nat domain and response

:::definition "nat-add-input-domain" (uses := "source-value-forms, source-runtime-model") (lean := "FirBlueprint.Targets.NatArgument, FirBlueprint.Targets.NatAddInputs") (autoDeps := false)
For a runtime $`s`, {name FirBlueprint.Targets.NatArgument}`NatArgument` relates $`v` to $`n` when $`v` is a tagged payload with
natural value $`n`, or a heap reference whose live cell contains {name Fir.LeanIR.Impure.HeapObject.natural}`.natural` $`n`.
Heap liveness comes from the actual decoder's successful lookup. This is not
yet a compiler ABI or runtime-validity predicate for every admitted payload.

The existing definitions read as follows:

For $`\mathit{req}` a request, $`s` an incoming runtime and $`x,y\in\mathbb{N}`,
write $`\operatorname{NatArg}(s,v,n)` for {name FirBlueprint.Targets.NatArgument}`NatArgument` applied to $`s,v,n`. Then

$$`\begin{aligned}
&\operatorname{Inputs}(\mathit{req},s,x,y)\\
&\quad\Longleftrightarrow\ \mathit{req}.\mathrm{name}=\mathrm{Nat.add}\\
&\qquad\land\ \exists v_x,v_y,\quad\mathit{req}.\mathrm{args}=[v_x,v_y]\\
&\qquad\qquad\land\ \operatorname{NatArg}(s,v_x,x)\land \operatorname{NatArg}(s,v_y,y).
\end{aligned}`

:::

:::definition "semantic-natural-response" (uses := "source-runtime-model, external_request_protocol") (lean := "FirTalos.Concrete.semanticNaturalExternalResponse") (autoDeps := false)
For runtime $`s` and natural $`n`, evaluate the source literal helper
`literal s (.nat n)` to a runtime/value pair. The canonical response
$`N(s,n)` takes that pair's value, heap and next allocation location, and
keeps the incoming world $`s.\mathsf{world}`. A response has no trace field;
resumption records the event separately. This specifies the complete
{name FirTalos.Concrete.semanticNaturalExternalResponse}`semanticNaturalExternalResponse`.
:::

Writing $`N(s,n)` for {name FirTalos.Concrete.semanticNaturalExternalResponse}`semanticNaturalExternalResponse` applied to $`s,n`, the response
relation is

$$`\begin{aligned}
\operatorname{Response}(\mathit{req},s,r)\iff{}&\exists x,y,\quad\operatorname{Inputs}(\mathit{req},s,x,y)\\
&\land\ r=N(s,x+y).
\end{aligned}`

These are notation for the associated existing definitions, not new predicates.
The complete response $`r` includes heap, allocation cursor and world.

{bpref "nat-add-contract"}[] associates the real definition.
{bpref "nat-add-realization"}[] proves the actual validation dispatcher succeeds
and returns that response for every request in this domain. The proof covers
tagged, heap and mixed arguments, and tagged or allocating results, with exact
heap/cursor/world behavior. It uses the original private handler rather than
a copy. Metadata is unrestricted because that handler ignores it.

The {bpref "nat-add-success-domain"}[converse theorem] proves that this is
also the exact success domain for requests named `Nat.add`. A successful call
forces two decodable natural arguments and the stated response. It imposes no
additional metadata policy. This allows an admission proof to recover the
arithmetic operands from a successful source call; it does not infer compiler
admissibility from handler success.

The original proposal also required `ValidNatBinaryMetadata(req)`. That predicate
was schematic and remains unimplemented. Declaration type metadata, ABI
compatibility and representation bounds require review at the compiler boundary;
an ABI lane alone does not distinguish Nat from Int.

## Metadata guards must match the implementation claim

{name Fir.LeanIR.Impure.ExternalImpl.Implements}`ExternalImpl.Implements` has the following meaning:

For implementation $`I` and specification relation $`S`,

$$`\begin{aligned}
&\operatorname{Implements}(I,S)\\
&\quad\Longleftrightarrow\ \forall\mathit{req},s,r,\\
&\qquad I.\mathrm{call}(\mathit{req},s)=\operatorname{ok}(r)
\ \Longrightarrow\ S(\mathit{req},s,r).
\end{aligned}`

It does not restrict that implication to compiler-valid requests. Since the
checked Nat handler succeeds for arbitrary metadata, a clause requiring a
metadata guard that can fail cannot describe all those successful responses.
This follows from the interface and checked handler theorem; it is a contract
design issue, not a newly tested implementation defect.

Options to review are a handler contract broad enough to cover its successes,
with compiler metadata derived separately; an explicitly restricted adapter
whose behavior is part of the intended implementation; or a domain-relative
correctness interface, with domain membership proved at every relevant source
call. The latter two require an explicit implementation/interface decision.
The existing Nat slice uses the first approach. No change to the global
{name Fir.LeanIR.Impure.ExternalImpl.Implements}`Implements` interface or endpoint is made here.

# Candidate primitive clauses and effects

These are the eleven names in the reviewed pure admission inventory, not a
complete enumeration of calls accepted by lowering or validation.

:::table +header
*
  * Primitive
  * Decoded inputs and mathematical result
  * Candidate response
*
  * {name}`Int.ofNat`
  * {name}`Nat` $`x`; integer result of {name}`Int.ofNat` applied to $`x`
  * Int representation decision below
*
  * {name}`Int.neg`
  * {name}`Int` $`x`; $`-x`
  * Int representation decision below
*
  * {name}`Int.add`, {name}`Int.sub`
  * {name}`Int` $`x`, $`y`; $`x+y`, $`x-y`
  * Int representation decision below
*
  * {name}`Int.natAbs`
  * {name}`Int` $`x`; result of {name}`Int.natAbs` applied to $`x`
  * Semantic natural response
*
  * {name}`Nat.add`, {name}`Nat.sub`
  * {name}`Nat` $`x`, $`y`; sum or truncated subtraction
  * Semantic natural response; only the Nat-addition realization is associated here
*
  * {name}`Int.decLt`
  * {name}`Int` $`x`, $`y`; truth of $`x < y`
  * Semantic scalar response, {name}`UInt8` zero or one
*
  * {name}`Nat.decEq`, {name}`Nat.decLt`, {name}`Nat.decLe`
  * {name}`Nat` $`x`, $`y`; truth of equality, $`<`, $`\leq`
  * Semantic scalar response, {name}`UInt8` zero or one
:::

Pure clauses preserve world. Scalar clauses preserve heap and next location.
Nat responses use the exact allocation behavior of {name Fir.LeanIR.Impure.literal}`literal`. Int responses
must reflect the reviewed representation choice. Initializer calls, mutating
operations and effects require their own clauses. The validation dispatcher
also includes {name}`Nat.mul`, strings and arrays. Leaving a family unreviewed does
not justify defining its successful executions away with a false clause.

## The Int representation decision
%%%
tag := "external-int-response-boundary"
%%%

The reviewed W6 {name Fir.Wasm.Concrete.semanticIntegerExternalResponse}`semanticIntegerExternalResponse` always allocates an integer
at the incoming {name Fir.LeanIR.Impure.RuntimeState.nextLocation}`nextLocation`; its cost model includes that allocation even
for zero. Validation's `encodeIntValue` uses a signed-32-bit tagged value when
possible. The recorded {InlineLean.lean}`Int.ofNat 0` probe returned tagged zero, preserving
heap and cursor, and could not equal any W6 canonical integer response.

We can preserve validation behavior and refine both representations
using the current handler laws. The {bpref "signed-admission"}[admission
criterion] isolates the remaining production change. The proof here
leaves the shared contracts intact. W6 and root still own that decision.
The published [validation encoder](https://github.com/ejgallego/lean-fir/blob/8f4222cb2b540b20020fd1c246da968e772295d6/Fir/Validation/LCNF.lean#L232) and
[W6 integer response](https://github.com/ejgallego/lean-fir/blob/8f4222cb2b540b20020fd1c246da968e772295d6/Fir/Wasm/Concrete/ExternalCorrectness.lean#L322) expose this difference. It prevents claiming
that the current contract covers validation; it does not refute the conditional
compiler theorem as stated.

## Which integers can cross the boundary?

:::definition "signed-response" (parent := "contracts") (uses := "source-runtime-model, semantic-natural-response, external_request_protocol") (lean := "FirBlueprint.Targets.Signed.small, FirBlueprint.Targets.Signed.tag?, FirBlueprint.Targets.Signed.signed, FirBlueprint.Targets.Signed.Argument, FirBlueprint.Targets.Signed.response") (autoDeps := false)
An integer in the signed 32-bit interval has a tag whose low
32 bits are its two's complement encoding. The semantic
response for a tag is the natural response for its unsigned
payload. All other results allocate an ordinary integer.
Accept a tagged operand up to 4294967295 or a live heap integer.
:::


:::theorem "signed-validation-values" (parent := "execution") (uses := "signed-response") (lean := "FirBlueprint.Targets.Signed.tag_iff, FirBlueprint.Targets.Signed.none_iff, FirBlueprint.Targets.Signed.immediate, FirBlueprint.Targets.Signed.payloadBound, FirBlueprint.Targets.Signed.tagged, FirBlueprint.Targets.Signed.encode, FirBlueprint.Targets.Signed.matches_iff, FirBlueprint.Targets.Signed.decode, FirBlueprint.Targets.Signed.reusable") (autoDeps := false)
Validation decodes exactly these arguments. Its encoder
returns the specified value, heap, next location and world.
The result is a valid operand after resumption. It agrees
with some heap-only integer response exactly outside the
signed 32-bit interval.
:::
:::proof "signed-validation-values" (uses := "semantic-natural-response, external_resumption")
Invert the two signed constructors and bound the payload
before converting to UInt64. A tag preserves heap and cursor.
The other case puts a fresh integer at the head of the heap.
The distinct reference constructors separate the responses.
:::


:::definition "signed-requests" (parent := "contracts") (uses := "signed-response, nat-add-input-domain, external_request_protocol") (lean := "FirBlueprint.Targets.Signed.Op, FirBlueprint.Targets.Signed.Op.name, FirBlueprint.Targets.Signed.Op.calc, FirBlueprint.Targets.Signed.Op.eval, FirBlueprint.Targets.Signed.Inputs, FirBlueprint.Targets.Signed.lookup?, FirBlueprint.Targets.Signed.source, FirBlueprint.Targets.Signed.contract") (autoDeps := false)
`Int.ofNat` takes a natural, `Int.neg` one integer and
`Int.add` and `Int.sub` two integers each. The relation fixes
arity, mathematical operands and the complete response, with
no metadata restriction. The source implementation runs the
validation dispatcher on these names and rejects the rest.
:::


:::theorem "signed-realization" (parent := "execution") (uses := "signed-requests") (lean := "FirBlueprint.Targets.Signed.eval_iff, FirBlueprint.Targets.Signed.dispatcher, FirBlueprint.Targets.Signed.validation_iff, FirBlueprint.Targets.Signed.lookup_iff, FirBlueprint.Targets.Signed.source_iff, FirBlueprint.Targets.Signed.implements") (autoDeps := false)
On these four names a successful validation call is equivalent
to the stated operand and response relation. The restricted
dispatcher realizes exactly the resulting contract.
:::
:::proof "signed-realization" (uses := "signed-validation-values, nat-add-success-domain")
Reduce each dispatch branch at the supplied name. Separate
wrong arity from a decoder fault. In the successful cases
the arguments determine the integer passed to the encoder.
:::


:::definition "signed-provider" (parent := "contracts") (uses := "signed-requests, concrete-value-relation, natural-operand-decoder, address-space") (lean := "FirBlueprint.Targets.Signed.readPayload, FirBlueprint.Targets.Signed.read, FirBlueprint.Targets.Signed.Lanes, FirBlueprint.Targets.Signed.Op.physical, FirBlueprint.Targets.Signed.bytes, FirBlueprint.Targets.Signed.allocate, FirBlueprint.Targets.Signed.provider, FirBlueprint.Targets.Signed.failed") (autoDeps := false)
Read immediate and promoted tags as signed payloads. For
other heap addresses require the integer decoder. Use the
natural allocator for tags and the signed limb allocator
otherwise. Predict errors at the same representation, including
the integer limb-count limit.
:::


:::theorem "signed-provider-laws" (parent := "execution") (uses := "signed-provider, concrete-runtime-relation, signed-requests") (lean := "FirBlueprint.Targets.Signed.readTagged, FirBlueprint.Targets.Signed.readHeap, FirBlueprint.Targets.Signed.read_refines, FirBlueprint.Targets.Signed.lanesOfIndex, FirBlueprint.Targets.Signed.lanes, FirBlueprint.Targets.Signed.physical_eq, FirBlueprint.Targets.Signed.handler, FirBlueprint.Targets.Signed.separate, FirBlueprint.Targets.Signed.integer, FirBlueprint.Targets.Signed.natural, FirBlueprint.Targets.Signed.scalar") (autoDeps := false)
The concrete provider satisfies all three W6 result laws
against the restricted implementation. It recovers the
mathematical result at any related request in the domain.
:::
:::proof "signed-provider-laws" (uses := "signed-realization, natural-operand-decoding, nat-rooted-refinement")
Read each argument using its actual related kind. The
integer law applies when validation allocates. The natural
law applies to tags, with the payload uniquely determined by
the response. No operation here returns a scalar.
:::


:::definition "signed-paid" (parent := "contracts") (uses := "signed-provider, concrete-runtime-relation, refinement-witness, address-space") (lean := "FirBlueprint.Targets.Signed.Paid") (autoDeps := false)
A paid invocation records the actual allocation, returned
lane, pure external postcondition, persistence of closure
allocations, residual budget, cursor equality and decoded integer.
:::


:::theorem "signed-boundary" (parent := "execution") (uses := "signed-paid, signed-requests, signed-response") (lean := "FirBlueprint.Targets.Signed.price, FirBlueprint.Targets.Signed.cursor, FirBlueprint.Targets.Signed.exhausted, FirBlueprint.Targets.Signed.invoke, FirBlueprint.Targets.Signed.boundary") (autoDeps := false)
A related call with `tobject` result and valid initial cursor
succeeds exactly when the price fits. A small nonnegative
integer is free. A small negative one needs 40 bytes for its
promoted tag, despite the unchanged semantic heap. Larger
magnitudes use the aligned integer price. Every sufficient
budget yields a paid invocation. Insufficient space gives
the predicted allocator error.
:::
:::proof "signed-boundary" (uses := "signed-provider-laws, signed-validation-values, signed-realization, nat-add-run-boundary")
Recover the operands and split on the signed tag test.
Apply the corresponding budgeted invocation rule. Read the
physical result back from the new runtime using its value
relation. On failure expose the allocator's limb count and
the first overflowing address.
:::


:::theorem "signed-admission" (parent := "execution") (uses := "signed-requests, signed-provider, external-call-shape") (lean := "FirBlueprint.Targets.Signed.family, FirBlueprint.Targets.Signed.excluded, FirBlueprint.Targets.Signed.admission") (autoDeps := false)
At a successful validation site for one of the four names,
assume a `tobject` result and equal argument and parameter
kind rows. Some cost satisfies the current production
`PureExternalSupported` union exactly when the result lies
outside the signed 32-bit interval. In that case the integer
rule admits the computed price.
:::
:::proof "signed-admission" (uses := "signed-realization, signed-validation-values")
Build the existing integer constructor from the call shape
in the heap case. A tag cannot equal a heap reference.
Neither the natural nor the scalar name family contains any
of the four operations, even when the response happens to
coincide with a natural response.
:::


:::definition "signed-unary" (parent := "contracts") (uses := "signed-requests, signed-provider") (lean := "FirBlueprint.Targets.Signed.unary, FirBlueprint.Targets.Signed.physical") (autoDeps := false)
Use one object argument and one object result for a unary
validation request and its corresponding concrete call.
:::


:::theorem "signed-acceptance" (parent := "execution") (uses := "signed-unary, signed-paid") (lean := "FirBlueprint.Targets.Signed.unaryRel, FirBlueprint.Targets.Signed.zero, FirBlueprint.Targets.Signed.negativeOne, FirBlueprint.Targets.Signed.endpoints") (autoDeps := false)
On any related runtimes with a valid cursor, `Int.ofNat 0`
returns physical word one with unchanged heaps at zero cost.
The heap-only price for zero is 40. With 40 bytes available
`Int.neg 1` returns a tag of 4294967295 that reads as minus
one. Both signed endpoints are tagged and each adjacent
integer outside the interval uses a heap cell.
:::
:::proof "signed-acceptance" (uses := "signed-boundary, signed-validation-values")
Instantiate the request relation with the encoded immediate
operands. Evaluate the signed tag and limb equations at the
four boundary values.
:::


# Realization includes availability on a stated domain

An implementation rejecting every call satisfies {name Fir.LeanIR.Impure.ExternalImpl.Implements}`Implements` for every
specification. Therefore existence of some implementation is insufficient
evidence of a useful specification, including for an always-false relation.

The rejecting-implementation probe is a small reproducible input for this
adequacy review, using FIR's actual definitions:

```
open Fir.LeanIR.Impure

example (specification : ExternalSpec) :
    rejectExternals.Implements specification := by
  intro request before response called
  cases called
```

It was checked at the source checkpoint above; this transcription installs no
new production declaration.

The intended realization shape names the implementation and adds availability.
For a reviewed domain predicate $`D`, the proposed requirements are

$$`\operatorname{Implements}(I,S)\quad\land\quad\forall q,s,\ D(q,s)\Rightarrow\exists r,\ I.\mathrm{call}(q,s)=\operatorname{ok}(r).`

Here $`I` names the intended implementation, rather than an existentially
chosen implementation, and $`D` remains a domain to review.

Define the domain independently of handler success and compiler admission,
and show which intended workload requests belong to it. An empty domain
would repeat the vacuity problem. State arity, metadata policy, argument
decoding and resource conditions explicitly. Family-by-family growth is
reasonable if its omissions remain visible. Failures or behavior outside the
domain are separate claims, subject to the chosen correctness interface.

The successful-return theorem already assumes successful source evaluation;
this specification-adequacy review does not add global totality as a new
premise. Source-handler realization also does not prove
{bpref "resident-linking"}[] for the installed Wasm helpers.

# Five generated calls with narrower argument kinds
%%%
tag := "tagged-calls"
%%%

Give two tagged inputs to a function whose import expects one or two
`tobject` values. Returning the import result takes six units of FIR fuel
from the named entry. The generated Wasm needs one unit of nesting depth.
These programs exercise a strict case of the ABI rule. Every argument can
be passed, yet no successful call here satisfies the production
`PureExternalSupported` predicate.

Consider payloads 4294967295 and 1. The first is a positive natural or
signed minus one, depending on the operation. Preparing it costs 40 bytes.
Both arguments are prepared even when the import only reads the first.
The {bpref "tagged-executable"}[executable calculation] gives the following
results, starting from the initial cursor 1024.

* `Nat.add` returns 4294967296 and `Int.ofNat` returns 4294967295.
  Each leaves the cursor at 1104.
* `Int.neg` returns 1 and `Int.add` returns 0. Both leave it at 1064.
* `Int.sub` returns minus two. Its promoted tag takes 40 more bytes,
  bringing the cursor to 1104.

:::definition "tagged-program" (parent := "contracts") (uses := "abi-kind-refinement, source-runtime-model") (lean := "FirBlueprint.Targets.TaggedCalls.Test, FirBlueprint.Targets.TaggedCalls.symbol, FirBlueprint.Targets.TaggedCalls.operands, FirBlueprint.Targets.TaggedCalls.program, FirBlueprint.Targets.TaggedCalls.entry, FirBlueprint.Targets.TaggedCalls.foreign, FirBlueprint.Targets.TaggedCalls.code, FirBlueprint.Targets.TaggedCalls.bindings, FirBlueprint.Targets.TaggedCalls.kinds, FirBlueprint.Targets.TaggedCalls.operation, FirBlueprint.Targets.TaggedCalls.physical") (autoDeps := false)
Each test constructs impure IR with two borrowed `tagged` parameters,
a single external call and a return at `tobject`. The physical entry
uses two i32 parameters and one local. The import occupies slot zero.
:::


:::theorem "tagged-compiler" (parent := "execution") (uses := "tagged-program, supported-export-package") (lean := "FirBlueprint.Targets.TaggedCalls.compiler, FirBlueprint.Targets.TaggedCalls.compiled, FirBlueprint.Targets.TaggedCalls.compiledArgs, FirBlueprint.Targets.TaggedCalls.strict, FirBlueprint.Targets.TaggedCalls.layout, FirBlueprint.Targets.TaggedCalls.installed") (autoDeps := false)
Each of the five programs passes lowering, validation, adaptation and
host resolution. The selected export is function one. The argument
row strictly refines the parameter row.
:::
:::proof "tagged-compiler" (uses := "abi-kind-refinement")
Reduce the compiler checks on each closed input. Recover local kinds
from the generated declaration and compute both argument compilations.
Read the retained import types to identify the installed host.
:::


:::definition "tagged-arithmetic" (parent := "contracts") (uses := "tagged-program, signed-response-shape, nat-rooted-handlers, signed-provider") (lean := "FirBlueprint.Targets.TaggedCalls.input, FirBlueprint.Targets.TaggedCalls.inputs, FirBlueprint.Targets.TaggedCalls.request, FirBlueprint.Targets.TaggedCalls.implementation, FirBlueprint.Targets.TaggedCalls.handler, FirBlueprint.Targets.TaggedCalls.answer, FirBlueprint.Targets.TaggedCalls.result, FirBlueprint.Targets.TaggedCalls.price, FirBlueprint.Targets.TaggedCalls.expected") (autoDeps := false)
Inputs range over unsigned 32-bit payloads. Addition on naturals and
conversion from naturals read unsigned values. The remaining operations
read signed two's-complement values. The predicted result costs zero
bytes for 0 through 2147483647 and 40 bytes otherwise.
:::


:::theorem "tagged-path" (parent := "execution") (uses := "tagged-arithmetic, pure-paid-body, external-call-shape") (lean := "FirBlueprint.Targets.TaggedCalls.operands32, FirBlueprint.Targets.TaggedCalls.response, FirBlueprint.Targets.TaggedCalls.oneLimb, FirBlueprint.Targets.TaggedCalls.charge, FirBlueprint.Targets.TaggedCalls.site, FirBlueprint.Targets.TaggedCalls.path") (autoDeps := false)
On every input pair in range both source implementations return the
predicted response. The price is exact. Each call admits a paid body
derivation and excludes production pure admission for every continuation,
response and price.
:::
:::proof "tagged-path" (uses := "tagged-compiler, nat-add-success-domain, signed-realization, signed-boundary, pure-row-criterion")
Each integer magnitude fits in a single limb. Construct the call shape
from the actual local reads, signature and handler result. Row equality
would contradict the two distinct ABI constructors. Directional
refinement supplies the call in the paid body.
:::


:::theorem "tagged-entry" (parent := "execution") (uses := "tagged-arithmetic, lcnf-entry-condition, concrete-value-relation") (lean := "FirBlueprint.Targets.TaggedCalls.providerLaws, FirBlueprint.Targets.TaggedCalls.enough, FirBlueprint.Targets.TaggedCalls.preparePair, FirBlueprint.Targets.TaggedCalls.prepare") (autoDeps := false)
Prepare both arguments on the initial heap, preserving their tagged
representations. The resulting entry satisfies the full frame at the
predicted price.
:::
:::proof "tagged-entry" (uses := "tagged-compiler, nat-rooted-refinement, signed-provider-laws")
Thread witness extension through two natural allocations. Each operand
and the result cost at most 40 bytes. The generated parameter layout
and empty cache supply the rest of the frame.
:::


:::definition "tagged-readback" (parent := "contracts") (uses := "tagged-arithmetic, return-post, address-space") (lean := "FirBlueprint.Targets.TaggedCalls.read?, FirBlueprint.Targets.TaggedCalls.last?, FirBlueprint.Targets.TaggedCalls.actual, FirBlueprint.Targets.TaggedCalls.allocate, FirBlueprint.Targets.TaggedCalls.failure, FirBlueprint.Targets.TaggedCalls.Success") (autoDeps := false)
Read the first return lane and the last concrete event in the resulting
heap using the operation's numeric interpretation. Success also records
the exact appended event, caller remainder and final cursor.
:::


:::theorem "tagged-kernel" (parent := "execution") (uses := "tagged-readback, concrete-runtime-relation") (lean := "FirBlueprint.Targets.TaggedCalls.related, FirBlueprint.Targets.TaggedCalls.provider, FirBlueprint.Targets.TaggedCalls.primitive, FirBlueprint.Targets.TaggedCalls.kernel") (autoDeps := false)
For represented inputs on any related store with the selected provider,
zero fuel exhausts the interpreter. At every positive fuel the actual
Wasm run reduces to one specified allocation or immediate encoding,
preserving the caller remainder on return.
:::
:::proof "tagged-kernel" (uses := "tagged-compiler, natural-operand-decoding, signed-provider-laws")
Decode the physical parameters at the declared import types. Reduce
the installed function, then the local reads, call, write and return
in the adapted entry. The host call consumes no further nesting depth.
:::


:::theorem "tagged-boundary" (parent := "execution") (uses := "tagged-readback, concrete-runtime-relation, address-space") (lean := "FirBlueprint.Targets.TaggedCalls.space, FirBlueprint.Targets.TaggedCalls.post, FirBlueprint.Targets.TaggedCalls.decoded, FirBlueprint.Targets.TaggedCalls.boundary") (autoDeps := false)
With a valid cursor, a related store, represented 32-bit arguments and
the specified handler, raw success is equivalent to positive depth and
room for the predicted result. Every success satisfies both readbacks.
At positive depth a shortfall traps at the initial cursor plus the price
and leaves the runtime intact.
:::
:::proof "tagged-boundary" (uses := "tagged-kernel, tagged-path, signed-boundary, nat-add-run-boundary")
The width bound rules out limb-count overflow. Apply the allocator
lemmas to the exact response. The runtime relation decodes the returned
word, and the newly appended event contains that very word.
:::


:::definition "tagged-invocation" (parent := "contracts") (uses := "tagged-readback, lcnf-entry-condition, concrete-export-termination") (lean := "FirBlueprint.Targets.TaggedCalls.Invocation") (autoDeps := false)
One invocation combines exclusion at the validation site, named source
execution, a prepared entry, refined export termination and raw runs at
every nesting bound on any caller remainder.
:::


:::theorem "tagged-named-run" (parent := "execution") (uses := "tagged-arithmetic, tagged-program, named-source-entry, lcnf-entry-condition, return-post") (tags := "program-instance, retire-after-return") (lean := "FirBlueprint.Targets.TaggedCalls.included, FirBlueprint.Targets.TaggedCalls.named, FirBlueprint.Targets.TaggedCalls.namedInvocation") (autoDeps := false)
For each of the five tagged calls and all input payloads of width at
most 32 bits, the fifth advance reaches an unframed yield. Fuel six
suffices to observe it. The generated export preserves any caller
suffix and pays the exact result price above the two input allocations.
:::
:::proof "tagged-named-run" (uses := "tagged-entry, tagged-path, named-paid-body, source-handler-replay")
The installed handler's successful responses agree with validation.
Prepare the arguments, use the actual response to price the binding,
and enter its body with both parameters bound.
:::

:::theorem "tagged-generated" (parent := "execution") (uses := "tagged-invocation, supported-export-package") (lean := "FirBlueprint.Targets.TaggedCalls.invocation, FirBlueprint.Targets.TaggedCalls.generated") (autoDeps := false)
For each program a single checked export satisfies the invocation
property on every pair of 32-bit payloads. The named validation run
finishes exactly at fuel six or above, with the specified observation.
:::
:::proof "tagged-generated" (uses := "tagged-named-run, tagged-compiler, tagged-path, tagged-boundary")
Specialize the named result to the empty suffix for the export
contract. The raw boundary gives the stronger target fuel and
readback conclusions on the same initial store.
:::


:::theorem "tagged-executable" (parent := "execution") (uses := "tagged-readback, tagged-arithmetic") (tags := "program-instance, retain-control") (lean := "FirBlueprint.Targets.TaggedCalls.execute?, FirBlueprint.Targets.TaggedCalls.prediction, FirBlueprint.Targets.TaggedCalls.executes, FirBlueprint.Targets.TaggedCalls.executable, FirBlueprint.Targets.TaggedCalls.examples") (autoDeps := false)
The runner looks up the export, prepares both inputs and executes it.
At zero fuel it returns no result. At positive fuel it reports the
mathematical answer twice and the initial cursor plus both input prices
and the result price. The examples include two copies of 2147483648
whose signed sum is minus 4294967296 with final cursor 1144.
:::
:::proof "tagged-executable" (uses := "tagged-generated")
Substitute the two actual allocations and the raw run at the requested
fuel. The singleton output and the last event give the two readings.
:::


# Calling several numeric imports in one body
%%%
tag := "numeric-bodies"
%%%

A single returned observation can depend on several different decoders.
The same physical payload may be used as a natural in one request and
as a signed integer in the next. The calculation below threads the
actual source heap and environment through every binding. It predicts
the whole observation and the space to reserve before executing Wasm.

:::definition "numeric-dispatch" (parent := "contracts") (uses := "signed-provider, nat-rooted-handlers, external-site-admission") (lean := "FirBlueprint.Targets.NumericBody.source, FirBlueprint.Targets.NumericBody.provider, FirBlueprint.Targets.NumericBody.Agrees") (autoDeps := false)
Dispatch natural addition to the addition implementation and the four
signed names to the signed implementation. Source agreement asks for
identical responses, including failures, on these five names.
:::


:::theorem "numeric-laws" (parent := "execution") (uses := "numeric-dispatch, concrete-runtime-relation, source-handler-inclusion") (lean := "FirBlueprint.Targets.NumericBody.agrees, FirBlueprint.Targets.NumericBody.included, FirBlueprint.Targets.NumericBody.integer, FirBlueprint.Targets.NumericBody.natural, FirBlueprint.Targets.NumericBody.scalar") (autoDeps := false)
The restricted source agrees on this domain. Every successful response
is also a validation response. The combined concrete table satisfies
all three refinement laws for the restricted source.
:::
:::proof "numeric-laws" (uses := "signed-provider-laws, nat-rooted-refinement")
The request relation preserves the name. Split on natural addition
on both sides and use the matching provider law for each result family.
:::


:::definition "numeric-body" (parent := "contracts") (uses := "numeric-dispatch, external-site-checkers, abi-kind-refinement") (lean := "FirBlueprint.Targets.NumericBody.Producer, FirBlueprint.Targets.NumericBody.Body, FirBlueprint.Targets.NumericBody.Result, FirBlueprint.Targets.NumericBody.one?, FirBlueprint.Targets.NumericBody.predict?, FirBlueprint.Targets.NumericBody.named?") (autoDeps := false)
A body is a sequence of natural literals at `tobject` and nonempty
external lets at the five numeric names, followed by a variable return.
Each import returns `tobject` and has wide parameters as in
{bpref "external-site-wide"}[]. The predictor binds actual arguments,
updates the source runtime and accumulates every result price, even
for discarded values.
:::


:::definition "numeric-binding" (parent := "contracts") (uses := "numeric-body, residual-external-data, pure-paid-body") (lean := "FirBlueprint.Targets.NumericBody.Typed, FirBlueprint.Targets.NumericBody.Valid, FirBlueprint.Targets.NumericBody.Ready") (autoDeps := false)
Successful compiled reads have semantically typed bindings whenever
the source lookup succeeds. A ready producer preserves this invariant
and residual validation. It contributes a known number of source steps
and extends any paid derivation for the remaining body.
:::


:::theorem "numeric-step" (parent := "execution") (uses := "numeric-binding, numeric-dispatch") (lean := "FirBlueprint.Targets.NumericBody.Typed.extend, FirBlueprint.Targets.NumericBody.three, FirBlueprint.Targets.NumericBody.literalReady, FirBlueprint.Targets.NumericBody.callReady, FirBlueprint.Targets.NumericBody.Producer.ready, FirBlueprint.Targets.NumericBody.Producer.complete") (autoDeps := false)
Every successful producer calculation is ready for an agreeing source
implementation. Conversely a returning suffix forces the calculation
to succeed, including reads of operands whose result is never used.
:::
:::proof "numeric-step" (uses := "external-site-response, external-site-wide, external-site-decision, pure-paid-numbers")
At a call, validation supplies directional refinement and the exact
destination read. Reconstruct the response from the operands, replay
staging, invocation and binding, then insert the result in the typed
environment. A literal takes just one advance.
:::


:::theorem "numeric-recognition" (parent := "execution") (uses := "numeric-body, numeric-binding, supported-function-package, source-fuel-runner") (lean := "FirBlueprint.Targets.NumericBody.Body.complete, FirBlueprint.Targets.NumericBody.Body.sound, FirBlueprint.Targets.NumericBody.Body.raw_iff, FirBlueprint.Targets.NumericBody.Body.named, FirBlueprint.Targets.NumericBody.readEntry, FirBlueprint.Targets.NumericBody.Body.recognizes") (autoDeps := false)
For a supported function with selected result `tobject` and exactly
its nonzero arity of arguments, a named return occurs precisely when
prediction succeeds and fuel is sufficient. The threshold is three
plus one per literal and three per call. The observation agrees in
value, heap, world and trace. No target frame or input type hypothesis
is needed for this source equivalence.
:::
:::proof "numeric-recognition" (uses := "numeric-step, source-run-fuel-threshold")
Induct down the validated body. A missing return binding faults.
Otherwise the return takes one advance and a terminal inspection.
The named entry adds one more advance. In reverse, remove the
determined prefix of a successful run at each producer.
:::


:::theorem "numeric-space" (parent := "execution") (uses := "numeric-body, lcnf-entry-condition, address-space, pure-cursor-syntax") (lean := "FirBlueprint.Targets.NumericBody.Body.priced, FirBlueprint.Targets.NumericBody.reprice") (autoDeps := false)
Every numeric body has the restricted syntax. Given any entry
frame, the same state and witness admit a proposed reserve exactly
when the initial cursor plus that reserve is at most 2³².
:::
:::proof "numeric-space" (uses := "numeric-step")
Inspect each producer. Replace just the cache frame’s
address budget, retaining the positive cursor and every other
entry fact. The reverse implication reads the new budget.
:::


:::theorem "numeric-preservation" (parent := "execution") (uses := "numeric-body, numeric-dispatch, supported-export-package, lcnf-entry-condition, concrete-export-termination, return-post, named-source-entry") (lean := "FirBlueprint.Targets.NumericBody.Result.post, FirBlueprint.Targets.NumericBody.Body.paid, FirBlueprint.Targets.NumericBody.Body.preserves, FirBlueprint.Targets.NumericBody.Body.namedPreserves, FirBlueprint.Targets.NumericBody.Body.fromValidationNamed, FirBlueprint.Targets.NumericBody.Body.fromValidation, FirBlueprint.Targets.NumericBody.Body.namedAgreement, FirBlueprint.Targets.NumericBody.Body.agreement") (autoDeps := false)
Use the entry frame with the actual bound parameters, the matching
cache layout and enough physical space for the prediction. A named
validation return or successful prediction gives the full terminal
source state (yielded value, empty frames and exact fuel threshold)
together with refined termination of the selected Wasm export for
every caller suffix. The final cursor is the initial cursor plus the
predicted charge. The original frame can record a reserve of zero.
For the combined provider, successful prediction also gives equality
of both FIR runners at every fuel, including suspended states.
:::
:::proof "numeric-preservation" (uses := "numeric-recognition, numeric-laws, numeric-space, pure-paid-export, named-paid-body, source-handler-replay")
Recover typed reads from the initial state relation. The prediction
builds the whole paid derivation at its computed charge. Apply the
shared named paid-body theorem (with handler inclusion for validation)
to keep the terminal state, exact fuel threshold, caller suffix and
exact cursor charge, and specialize to the empty suffix for the
earlier export forms. No uniform address-space law is required.
:::


## Finding the first unpaid binding

:::definition "numeric-depth-test" (parent := "contracts") (uses := "numeric-body") (lean := "FirBlueprint.Targets.NumericBody.simple, FirBlueprint.Targets.NumericBody.singleDepth") (autoDeps := false)
Check for a nonempty instruction list consisting of local reads
and writes, constants, imported calls, returns and unreachable
instructions.
:::

:::theorem "numeric-depth" (parent := "execution") (uses := "numeric-depth-test, pure-paid-body, pure-cursor-syntax, supported-function-package") (lean := "FirBlueprint.Targets.NumericBody.simpleArgs, FirBlueprint.Targets.NumericBody.layout, FirBlueprint.Targets.NumericBody.generatedDepth, FirBlueprint.Targets.NumericBody.singleDepth_run") (autoDeps := false)
Every adapted numeric body with a paid derivation passes the test.
Zero nesting fuel runs out. All positive limits give the same run.
:::
:::proof "numeric-depth" (uses := "numeric-preservation")
Invert compilation of each binding. Argument lists emit local reads
or constants, and the supported package identifies every call as
an import. Induction on the resulting list rules out tail calls and
shows that positive nesting limits are interchangeable.
:::

:::definition "numeric-error" (parent := "contracts") (uses := "numeric-body, address-space") (lean := "FirBlueprint.Targets.NumericFault.reason, FirBlueprint.Targets.NumericFault.requestError") (autoDeps := false)
From the requested extent, subtract the header and divide by
the slot width. If this count cannot fit the header field, report
the field and count. Otherwise report the requested end address.
:::

:::theorem "numeric-error-exact" (parent := "execution") (uses := "numeric-error, numeric-dispatch") (lean := "FirBlueprint.Targets.NumericFault.extent, FirBlueprint.Targets.NumericFault.small, FirBlueprint.Targets.NumericFault.naturalError, FirBlueprint.Targets.NumericFault.signedError") (autoDeps := false)
This calculation gives the exact memory error of an unpaid
request, including objects larger than the entire address space.
:::
:::proof "numeric-error-exact" (uses := "signed-boundary")
For a heap number, the header and each limb occupy whole slots.
Recover the original count by division. An immediate or promoted
tag is too small to overflow the header field.
:::

:::definition "numeric-scan" (parent := "contracts") (uses := "numeric-body, numeric-error, address-space") (lean := "FirBlueprint.Targets.NumericFault.Stop, FirBlueprint.Targets.NumericFault.first?") (autoDeps := false)
Replay the predictor from a given cursor. Stop at the first
binding that would exceed the address limit. Record its name,
the cursor, requested bytes, trace length before the call and
memory error. Interpret an empty scan only after successful
source prediction.
:::

:::theorem "numeric-scan-prices" (parent := "execution") (uses := "numeric-scan, pure-paid-body") (lean := "FirBlueprint.Targets.NumericFault.measure, FirBlueprint.Targets.NumericFault.predicted, FirBlueprint.Targets.NumericFault.direct, FirBlueprint.Targets.NumericFault.clear") (autoDeps := false)
The scan uses the actual binding prices. When the total fits,
the scan finds no failing binding.
:::
:::proof "numeric-scan-prices" (uses := "numeric-step, numeric-space")
Identify the response to each request and use uniqueness of its
price. Remove the first charge from the available space and
continue with the extended source environment.
:::

:::definition "numeric-stop" (parent := "contracts") (uses := "numeric-depth-test, numeric-scan") (lean := "FirBlueprint.Targets.NumericFault.Flat, FirBlueprint.Targets.NumericFault.Traps, FirBlueprint.Targets.NumericFault.failed, FirBlueprint.Targets.NumericFault.Stops") (autoDeps := false)
A finite structured execution reaches the predicted cursor.
Executing the remaining instructions there traps at every positive
nesting limit with a memory failure recorded in the store.
:::

:::theorem "numeric-trap-path" (parent := "execution") (uses := "numeric-stop") (lean := "FirBlueprint.Targets.NumericFault.same, FirBlueprint.Targets.NumericFault.thread, FirBlueprint.Targets.NumericFault.through, FirBlueprint.Targets.NumericFault.immediate") (autoDeps := false)
An imported failure traps immediately. The same trap propagates
back along a finite path from a flat program with no pending frames.
:::
:::proof "numeric-trap-path" (uses := "numeric-depth")
Invert each structured step and replay the instruction in the
raw interpreter. The unexecuted suffix still passes the instruction
test, even when it is empty.
:::

:::definition "numeric-rejection" (parent := "contracts") (uses := "numeric-dispatch, numeric-error, concrete-runtime-relation") (lean := "FirBlueprint.Targets.NumericFault.Rejects") (autoDeps := false)
When the source request succeeds, its concrete operands are
related and the requested allocation cannot fit, require the
installed table to return the predicted memory error. This
additional condition belongs to the proof of failure.
:::

:::theorem "numeric-denial" (parent := "execution") (uses := "numeric-stop, numeric-rejection") (lean := "FirBlueprint.Targets.NumericFault.addition, FirBlueprint.Targets.NumericFault.rejects, FirBlueprint.Targets.NumericFault.literal, FirBlueprint.Targets.NumericFault.external") (autoDeps := false)
The combined provider satisfies the rejection condition. For
any table satisfying it, both an unpaid literal and an unpaid
external binding lead to a physical trap.
:::
:::proof "numeric-denial" (uses := "numeric-trap-path, numeric-error-exact, signed-boundary, nat-rooted-refinement")
Decode the actual lanes and identify the allocation attempted by
the handler. For an external call, run the argument instructions
up to the import. For a literal, the import takes no arguments.
:::

:::theorem "numeric-first-trap" (parent := "execution") (uses := "numeric-stop, numeric-scan, numeric-rejection, lcnf-entry-condition") (lean := "FirBlueprint.Targets.NumericFault.reach, FirBlueprint.Targets.NumericFault.traps") (autoDeps := false)
If the predicted total does not fit, the scan finds a binding.
Every positive nesting limit produces the same Wasm trap at
the predicted cursor with the predicted trace length and error.
:::
:::proof "numeric-first-trap" (uses := "numeric-denial, numeric-scan-prices, numeric-trap-path, numeric-preservation, numeric-depth")
Set the reserve to all remaining bytes. Advance each affordable
binding with its exact cursor change. At the first unaffordable
binding, propagate the import failure back to the export entry.
:::

:::definition "numeric-boundary" (parent := "contracts") (uses := "numeric-body, numeric-scan, numeric-stop, return-post") (lean := "FirBlueprint.Targets.NumericFault.Boundary") (autoDeps := false)
Raw success is equivalent to positive nesting fuel and sufficient
space. Every success refines the source return and has the exact
final cursor. An empty scan is equivalent to sufficient space.
A reported binding determines the cursor, trace length and
recorded error at the trap for every positive limit.
:::

:::theorem "numeric-exact" (parent := "execution") (uses := "numeric-boundary, numeric-rejection, supported-export-package, lcnf-entry-condition") (lean := "FirBlueprint.Targets.NumericFault.boundary, FirBlueprint.Targets.NumericFault.fromValidation") (autoDeps := false)
A named validation return with nonempty bound arguments gives
the prediction, source fuel bound and exact Wasm boundary at a
related entry for any table satisfying the rejection condition
and the usual result laws. The recorded reserve may be zero.
:::
:::proof "numeric-exact" (uses := "numeric-recognition, numeric-preservation, numeric-scan-prices, numeric-first-trap, numeric-depth")
Recover the source prediction. If the total fits, preservation
at one sufficiently large limit determines all positive runs.
Otherwise the first unpaid request rules out every success.
The paid prefix preserves the table, so its rejection condition
still applies at the failing call.
:::

## Five imports in one generated export
%%%
tag := "mixed-arithmetic"
htmlSplit := .never
%%%

Take two natural payloads `a` and `b` between zero and `4294967295`
inclusive. Write `z = a + b`. The entry adds them as naturals, converts
the sum to an integer, negates it, subtracts the positive integer and
adds that integer back. The final result is `−z`. Reading the intermediate
values from the final store also tests that later calls preserve
the earlier values.

:::definition "mixed-program" (parent := "contracts") (uses := "numeric-body, tagged-program") (lean := "FirBlueprint.Targets.MixedArithmetic.step, FirBlueprint.Targets.MixedArithmetic.body, FirBlueprint.Targets.MixedArithmetic.mainDecl, FirBlueprint.Targets.MixedArithmetic.prog, FirBlueprint.Targets.MixedArithmetic.symbolic, FirBlueprint.Targets.MixedArithmetic.raw, FirBlueprint.Targets.MixedArithmetic.physical, FirBlueprint.Targets.MixedArithmetic.Compiled, FirBlueprint.Targets.MixedArithmetic.Generated") (autoDeps := false)
The five imports occupy indices zero through four in execution
order. The sole defined function has two tagged inputs, five
object locals and one object result. Export lookup selects index five.
:::


:::theorem "mixed-compiler" (parent := "execution") (uses := "mixed-program, supported-export-package") (lean := "FirBlueprint.Targets.MixedArithmetic.producer, FirBlueprint.Targets.MixedArithmetic.plan, FirBlueprint.Targets.MixedArithmetic.static, FirBlueprint.Targets.MixedArithmetic.lowered, FirBlueprint.Targets.MixedArithmetic.checked, FirBlueprint.Targets.MixedArithmetic.translated, FirBlueprint.Targets.MixedArithmetic.wasmValid, FirBlueprint.Targets.MixedArithmetic.pipeline, FirBlueprint.Targets.MixedArithmetic.compiled") (autoDeps := false)
The source body fits the numeric grammar. Supported lowering,
symbolic validation, Talos adaptation and host resolution succeed.
The selected function has the displayed physical body and result kind.
:::
:::proof "mixed-compiler" (uses := "tagged-compiler")
Check lowering, the two validators and translation separately.
Normalize the external names before checking import uniqueness.
Use the pipeline equations to select the generated declaration
and its export in one context.
:::


:::definition "mixed-prediction" (parent := "contracts") (uses := "mixed-program, numeric-body, signed-response-shape") (lean := "FirBlueprint.Targets.MixedArithmetic.issue, FirBlueprint.Targets.MixedArithmetic.issueInt, FirBlueprint.Targets.MixedArithmetic.s1, FirBlueprint.Targets.MixedArithmetic.s2, FirBlueprint.Targets.MixedArithmetic.s3, FirBlueprint.Targets.MixedArithmetic.s4, FirBlueprint.Targets.MixedArithmetic.s5, FirBlueprint.Targets.MixedArithmetic.cost, FirBlueprint.Targets.MixedArithmetic.count, FirBlueprint.Targets.MixedArithmetic.prediction, FirBlueprint.Targets.MixedArithmetic.events") (autoDeps := false)
The five predicted states retain every event. The meter sums
the response costs including the intermediate values. The location
counter records source heap allocations, starting from zero.
:::


:::theorem "mixed-cost" (parent := "execution") (uses := "mixed-prediction, tagged-arithmetic") (lean := "FirBlueprint.Targets.MixedArithmetic.int_eq, FirBlueprint.Targets.MixedArithmetic.readable, FirBlueprint.Targets.MixedArithmetic.survives, FirBlueprint.Targets.MixedArithmetic.keep, FirBlueprint.Targets.MixedArithmetic.computed, FirBlueprint.Targets.MixedArithmetic.uncons, FirBlueprint.Targets.MixedArithmetic.calls, FirBlueprint.Targets.MixedArithmetic.bounded, FirBlueprint.Targets.MixedArithmetic.totalCost, FirBlueprint.Targets.MixedArithmetic.calculated, FirBlueprint.Targets.MixedArithmetic.value, FirBlueprint.Targets.MixedArithmetic.retained, FirBlueprint.Targets.MixedArithmetic.trace, FirBlueprint.Targets.MixedArithmetic.cursor") (autoDeps := false)
The body predicts `−z` and a reserve of zero for `z = 0`,
120 bytes for `1 ≤ z ≤ 2147483647` and 200 bytes above that.
The source allocates no heap cells through `1073741824`,
one through `2147483647`, two at `2147483648` and four above it.
These figures exclude input preparation.
:::
:::proof "mixed-cost" (uses := "tagged-path, signed-realization, signed-boundary")
The sum fits a source natural tag. Each signed magnitude fits
one limb. Small negative integers still need promoted tags in
wasm32. The doubled negative crosses the source boundary first.
An allocation goes above all earlier heap keys, preserving the
positive operand for subtraction and addition and every result
for later inspection.
:::


:::definition "mixed-invocation" (parent := "contracts") (uses := "mixed-prediction, numeric-depth-test, numeric-dispatch, tagged-readback, lcnf-entry-condition") (lean := "FirBlueprint.Targets.MixedArithmetic.parameters, FirBlueprint.Targets.MixedArithmetic.Invocation, FirBlueprint.Targets.MixedArithmetic.event?, FirBlueprint.Targets.MixedArithmetic.inspect?, FirBlueprint.Targets.MixedArithmetic.history, FirBlueprint.Targets.MixedArithmetic.endCursor, FirBlueprint.Targets.MixedArithmetic.execute?") (autoDeps := false)
Prepare both arguments in the initial store. The runner resolves
the export, invokes Wasm, checks five names in order and reads
the result lanes using the final heap. The first event uses the
natural decoder. The other four use the signed decoder.
:::


:::theorem "mixed-run" (parent := "execution") (uses := "mixed-invocation, supported-export-package, return-post") (tags := "program-instance, retain-control") (lean := "FirBlueprint.Targets.MixedArithmetic.atOne, FirBlueprint.Targets.MixedArithmetic.enough, FirBlueprint.Targets.MixedArithmetic.decoded, FirBlueprint.Targets.MixedArithmetic.invocation, FirBlueprint.Targets.MixedArithmetic.generated") (autoDeps := false)
One compilation works for every input pair in range. The two
source handlers agree at every fuel. The named source run
finishes exactly from fuel 18. The raw Wasm run exhausts fuel at
zero and satisfies the refined return postcondition at every
positive nesting limit.
:::
:::proof "mixed-run" (uses := "mixed-compiler, mixed-cost, numeric-depth, numeric-preservation, tagged-entry, numeric-laws")
Build the entry from the tagged arguments and the combined
provider laws. Start with a zero reserve and recover the actual
space from the two input allocations. Apply agreement. Each
successful import consumes three source transitions. At the target,
all calls are imports and no instruction requests a tail call.
Thus one level suffices for the entire straight-line body.
:::


:::theorem "mixed-agreement" (parent := "execution") (uses := "mixed-invocation, mixed-prediction, concrete-runtime-relation") (lean := "FirBlueprint.Targets.MixedArithmetic.inspect, FirBlueprint.Targets.MixedArithmetic.executes, FirBlueprint.Targets.MixedArithmetic.agreement") (autoDeps := false)
For every positive nesting limit the runner returns `−z`,
the list `[z, z, −z, −2z, −z]` and the final heap cursor.
The cursor starts at 1024, adds 40 per input above `2147483647`
and then the body charge. The runner returns no result at zero.
The source conclusion identifies the complete return observation
and the exact location counter.
:::
:::proof "mixed-agreement" (uses := "mixed-run, mixed-cost, natural-operand-decoding, signed-provider-laws")
Match the five source events against the concrete trace.
Use the retained value interpretations to decode each recorded
lane in the same final heap. The second use of the positive
integer still reads the original value even when it occupies a
heap cell.
:::


## Reading the failing import from the trap

Fix two immediate inputs, each at most `2147483647`. Start at
any aligned cursor from `1024` through `4294967296` with no live
objects. The allocator may have consumed an arbitrary prefix.
There is no need to run an experiment with a four-gigabyte heap.

:::definition "mixed-pressure" (parent := "contracts") (uses := "mixed-prediction, numeric-scan") (lean := "FirBlueprint.Targets.MixedArithmetic.blocked, FirBlueprint.Targets.MixedArithmetic.next, FirBlueprint.Targets.MixedArithmetic.chain, FirBlueprint.Targets.MixedArithmetic.site?, FirBlueprint.Targets.MixedArithmetic.pressure") (autoDeps := false)
For a positive sum, divide remaining bytes by 40. The quotient
counts affordable allocations. Add two to the index if the first
two results fit immediate lanes. An index below five selects
the first unpaid binding. A zero sum is always free.
:::

:::theorem "mixed-pressure-scan" (parent := "execution") (uses := "mixed-pressure, mixed-program") (lean := "FirBlueprint.Targets.MixedArithmetic.scanStep, FirBlueprint.Targets.MixedArithmetic.prices, FirBlueprint.Targets.MixedArithmetic.charges, FirBlueprint.Targets.MixedArithmetic.site_none, FirBlueprint.Targets.MixedArithmetic.scan, FirBlueprint.Targets.MixedArithmetic.site") (autoDeps := false)
This formula agrees with the binding scan. The number of
completed calls identifies the failing binder, and the error
records the requested end address.
:::
:::proof "mixed-pressure-scan" (uses := "mixed-cost, numeric-error-exact")
Calculate the five individual charges. Each is zero or 40.
For positive sums the last three are always 40. Split according
to how many such charges fit at the initial cursor.
:::

:::definition "mixed-shifted" (parent := "contracts") (uses := "mixed-program, nat-pressure-store") (lean := "FirBlueprint.Targets.MixedArithmetic.startAt, FirBlueprint.Targets.MixedArithmetic.lanes") (autoDeps := false)
Keep the two immediate words and replace the initial heap by
the empty live heap at the given cursor.
:::

:::theorem "mixed-pressure-entry" (parent := "execution") (uses := "mixed-shifted, numeric-dispatch, lcnf-entry-condition") (lean := "FirBlueprint.Targets.MixedArithmetic.encoded, FirBlueprint.Targets.MixedArithmetic.prepareAt") (autoDeps := false)
Every such pair and cursor gives a generated entry with zero
reserve for any table satisfying the three result laws.
:::
:::proof "mixed-pressure-entry" (uses := "mixed-compiler, nat-pressure-shift, tagged-entry")
Encode the words in the generated parameter frame. The shifted
heap has no live allocation obligations. The cache and closure
tables are unchanged.
:::

:::definition "mixed-report" (parent := "contracts") (uses := "mixed-pressure, mixed-invocation") (lean := "FirBlueprint.Targets.MixedArithmetic.Report, FirBlueprint.Targets.MixedArithmetic.audit?, FirBlueprint.Targets.MixedArithmetic.expected") (autoDeps := false)
On success, read the answer and all five events from memory.
On an address trap, use the actual trace length to select the
binding and subtract the cursor from the failing address to read
the charge. The reader takes no source states or predictions.
:::

:::theorem "mixed-pressure-exact" (parent := "execution") (uses := "mixed-report, mixed-shifted, supported-export-package") (lean := "FirBlueprint.Targets.MixedArithmetic.audit, FirBlueprint.Targets.MixedArithmetic.allCursors, FirBlueprint.Targets.MixedArithmetic.edge") (autoDeps := false)
One compilation handles every immediate pair and valid cursor.
The reader returns exactly the predicted report at all positive
nesting limits. With 120 bytes free, a sum of `2147483647` fills
the heap exactly. Increasing the sum by one makes `Int.sub` trap
after three successful calls with requested end `4294967336`.
:::
:::proof "mixed-pressure-exact" (uses := "mixed-pressure-entry, mixed-pressure-scan, mixed-agreement, numeric-laws, numeric-denial, numeric-exact")
Apply the exact boundary using the combined provider. Decode the
result and trace on success. On failure, identify the binding
by its position in the fixed sequence of imports and read the
address error from the host. Both edge cases reduce directly.
:::

:::theorem "tagged-promotion-boundary" (parent := "execution") (uses := "tagged-arithmetic, lcnf-entry-condition, return-post, address-space") (lean := "FirBlueprint.Targets.TaggedCalls.promotedNamed, FirBlueprint.Targets.TaggedCalls.promotionFrontiers, FirBlueprint.Targets.TaggedCalls.promotedBoundary") (autoDeps := false)
Adding one to `2147483647` crosses the immediate range. The fresh
frame admits a reservation of 39 bytes. That reservation cannot pay the
40-byte charge, yet the machine has room and the export moves the
cursor from 1024 to 1064. On an empty live heap at a valid shifted
frontier, positive target fuel succeeds exactly when 40 bytes fit.
With less space the host reports address exhaustion at the requested
end address. The nearest valid failing frontier leaves 32 bytes.
:::
:::proof "tagged-promotion-boundary" (uses := "tagged-compiler, tagged-named-run, numeric-space, mixed-pressure-entry, tagged-boundary")
Use the five advances to identify the state returned on fuel exhaustion.
Weaken the recorded reserve on the same initial store. For shifted
stores, apply the exact execution criterion and use eight-byte alignment
to locate the last failing case.
:::

## What must a handler do on exhaustion?
%%%
tag := "unpaid-requests"
htmlSplit := .never
%%%

The entry condition supplies three laws about successful results.
For a natural or integer they assume a successful allocation.
Which additional behavior can a caller observe when the allocation
would fail? Consider again the five separate exports with one
import each.

:::definition "unpaid-host" (parent := "contracts") (uses := "tagged-program, tagged-readback") (lean := "FirBlueprint.Targets.Unpaid.apply, FirBlueprint.Targets.Unpaid.host, FirBlueprint.Targets.Unpaid.resume, FirBlueprint.Targets.Unpaid.fault?") (autoDeps := false)
Translate a provider response to a single lane or a host failure.
Read the memory error, if any, from the trapped store.
:::

:::theorem "unpaid-inversion" (parent := "execution") (uses := "unpaid-host, supported-export-package") (lean := "FirBlueprint.Targets.Unpaid.invoke, FirBlueprint.Targets.Unpaid.raw, FirBlueprint.Targets.Unpaid.error_iff") (autoDeps := false)
For any table and any physical argument words, the generated
export traps with a given memory error exactly when the table
returns that error on the actual request. This holds at every
positive nesting limit and with any caller stack suffix.
:::
:::proof "unpaid-inversion" (uses := "tagged-compiler, tagged-kernel")
Reduce the local reads and import call. A well-typed return
continues with the local write and return. A lane mismatch is
distinguishable from a memory error. Invert the remaining cases
of the host failure translation.
:::

:::definition "unpaid-spec" (parent := "contracts") (uses := "numeric-dispatch, tagged-boundary") (lean := "FirBlueprint.Targets.Unpaid.Laws, FirBlueprint.Targets.Unpaid.Exact") (autoDeps := false)
Keep the three result laws. Require all positive runs to have
the refined return, trace and cursor when the request fits, and
the specified address trap otherwise.
:::

:::theorem "unpaid-criterion" (parent := "execution") (uses := "unpaid-spec, numeric-rejection, concrete-runtime-relation") (lean := "FirBlueprint.Targets.Unpaid.request, FirBlueprint.Targets.Unpaid.denied, FirBlueprint.Targets.Unpaid.paid, FirBlueprint.Targets.Unpaid.exact_iff") (autoDeps := false)
For represented inputs and a valid frontier, this behavior is
equivalent to one conditional equation. If the result would not
fit, the table must return address exhaustion with the requested
end address on this request. No condition on unrelated failures
is necessary. The combined provider satisfies the equation.
:::
:::proof "unpaid-criterion" (uses := "unpaid-inversion, numeric-denial, numeric-laws, tagged-boundary")
Use the result laws to determine affordable responses. For
unaffordable responses, necessity follows by reading a single
trap at depth one. The equation then forces the complete trap
at every positive depth.
:::

:::definition "unpaid-replacement" (parent := "contracts") (uses := "unpaid-spec, numeric-dispatch") (lean := "FirBlueprint.Targets.Unpaid.replaceError") (autoDeps := false)
A test table replaces an address exhaustion error with a chosen
word and leaves the heap unchanged. It forwards every other
response. This table is confined to the proof.
:::

:::theorem "unpaid-arbitrary" (parent := "execution") (uses := "unpaid-replacement, numeric-rejection") (lean := "FirBlueprint.Targets.Unpaid.unchanged, FirBlueprint.Targets.Unpaid.dispatch, FirBlueprint.Targets.Unpaid.arbitrary, FirBlueprint.Targets.Unpaid.notRejects") (autoDeps := false)
The test table satisfies all three result laws. At an unpaid
call it violates the rejection condition and the generated
export successfully returns the chosen word.
:::
:::proof "unpaid-arbitrary" (uses := "unpaid-inversion, tagged-boundary, numeric-laws, unpaid-criterion")
Each result law fixes a successful response, so the replacement
never affects a case covered by a law. For an unpaid call,
reduce the combined provider to the corresponding allocator
and evaluate the replacement branch.
:::

:::definition "unpaid-difference" (parent := "contracts") (uses := "unpaid-replacement, mixed-shifted, lcnf-entry-condition, return-post") (lean := "FirBlueprint.Targets.Unpaid.Difference") (autoDeps := false)
Compare two entries for the same source run, arguments, initial
runtime and zero reserve. The combined provider traps. The test
table returns a chosen immediate, also visible in the trace,
which disagrees with the source and violates return refinement.
:::

:::theorem "unpaid-separation" (parent := "execution") (uses := "unpaid-difference, supported-export-package") (lean := "FirBlueprint.Targets.Unpaid.widen, FirBlueprint.Targets.Unpaid.readWord, FirBlueprint.Targets.Unpaid.wrong, FirBlueprint.Targets.Unpaid.difference, FirBlueprint.Targets.Unpaid.difference_iff, FirBlueprint.Targets.Unpaid.attainable, FirBlueprint.Targets.Unpaid.separation") (autoDeps := false)
For immediate inputs, this difference occurs exactly when the
request cannot fit. Every chosen immediate gives a wrong result.
At a valid cursor there is such an input pair exactly when fewer
than 40 bytes remain and the operation is not `Int.ofNat`.
:::
:::proof "unpaid-separation" (uses := "unpaid-arbitrary, unpaid-inversion, mixed-pressure-entry, tagged-generated, tagged-readback, numeric-denial")
Build both entries with the same generated frame. An unpaid
answer lies outside the immediate range. Decode the chosen word
in the result and in the new event. For the converse, a paid
allocation precludes the first table's trap. The witnesses use
`2147483647 + 1` for both additions, `−1` for negation and
`0 − 1` for subtraction. Converting an immediate natural is free.
:::

:::definition "unpaid-universal" (parent := "contracts") (uses := "unpaid-spec, tagged-readback, return-post") (lean := "FirBlueprint.Targets.Unpaid.install, FirBlueprint.Targets.Unpaid.Safe, FirBlueprint.Targets.Unpaid.Total") (autoDeps := false)
Vary just the installed table over implementations of the result
laws. Partial correctness requires refinement on every success.
Total correctness also requires success and the full trace and
cursor postcondition at every positive nesting limit, with an
arbitrary caller stack suffix.
:::

:::theorem "unpaid-robust" (parent := "execution") (uses := "unpaid-universal, lcnf-entry-condition, concrete-runtime-relation") (lean := "FirBlueprint.Targets.Unpaid.entry_iff, FirBlueprint.Targets.Unpaid.total_safe, FirBlueprint.Targets.Unpaid.robust") (autoDeps := false)
For any related store and represented 32-bit payload pair, both
properties are equivalent to having space for the actual result.
At an existing entry, the three result laws characterize precisely
which table replacements preserve the entry condition.
:::
:::proof "unpaid-robust" (uses := "unpaid-criterion, unpaid-arbitrary, unpaid-separation")
With space, apply the paid branch uniformly. Without space,
replace the error by the immediate zero. The export then returns
a wrong value, contradicting even partial correctness.
For entry transport, preserve each empty or populated cache slot,
all reuse facts, the closure tables and the recorded budget.
:::

# What remains at the compiler boundary

{bpref "nat-add-admission"}[] consumes an existing {name FirTalos.Concrete.ExternalCallShape}`ExternalCallShape`, decoded
Nat operands, a {name Fir.Wasm.AbiKind.tobject}`.tobject` result kind and equal parameter/argument ABI rows.
It derives the canonical response and constructs natural-result admission at
{name Fir.Wasm.Concrete.naturalAllocationBytes}`naturalAllocationBytes` applied to $`x+y`. The general call shape provides directional
argument refinement, which does not imply that row equality.

The {bpref "pure-row-criterion"}[exact admission criterion] proves
row equality necessary for production pure admission. The
{bpref "pure-paid-export"}[execution theorem] instead accepts directional
argument refinement. Its {bpref "pure-paid-numbers"}[signed application]
also covers tagged results under the declared handler laws.

The stronger {bpref "nat-add-admission-from-call"}[call-based theorem] derives
the natural operands and their live decoding from the successful call already
stored in the {bpref "external-call-shape"}[call shape], once its name is
identified as `Nat.add`. The result kind and row equality remain explicit.

The {bpref "nat-fragment-call-shape"}[canonical call construction]
derives both rows from the retained external and the actual local
kinds. The {bpref "nat-add-site"}[general criterion] inverts
residual validation at any ordinary external addition. The
{bpref "external-site-separation"}[five generated examples] even
exclude the whole current-step judgment. The global {bpref "external-admission"}[]
must also derive operation coverage, compiled signatures, provenance, result
ABI and exact cost. Those compiler facts do not belong inside the primitive
source specification.

## Do not confuse staging with a successful operation
%%%
tag := "nat-add-phase-boundary"
htmlSplit := .never
%%%

The source let rule evaluates the argument expressions and saves a bind frame.
The checked {bpref "nat-add-source-staging"}[staging equation] does this for
*every* external implementation: no handler has run yet. Declaration lookup
and arity processing happen at `invokeName`; if they produce an external
request, `executeStep` invokes the implementation on the prepared waiting
runtime. The {bpref "nat-add-response-from-external-step"}[external-step theorem]
recovers the Nat response from success at this later boundary.

This distinction matters to {bpref "nat-add-site"}[the admission construction].
The call-based theorem consumes a record which already contains a successful
handler equation. It removes the separate operand-decoding premise from that
record; it does not manufacture success from the earlier staging transition.
Likewise, a `tobject` ABI fact allows many object shapes and does not by itself
prove that a live heap object contains a natural number.

The {bpref "external-site-response"}[two-step proof] now obtains
that equation from a returning suffix in any caller stack.
The {bpref "external-site-decision"}[executable checks] determine
which validated numeric sites admit the original rule and which
support the directional execution proof. A change to shared
admission interfaces would still need review.

The first checked instance of the staging route uses two natural literals.
{bpref "nat-add-literal-domain"}[Literal construction] establishes the operand
domain in the runtime after *both* literals, including preservation of the first
heap value across the second allocation. The
{bpref "nat-add-literal-prefix"}[source-prefix theorem] reaches staging in three
steps and derives handler success from that domain. It assumes the displayed
literal/call syntax and distinct operand binder names, rather than a successful
handler or a Nat decoding certificate. The {bpref "nat-fragment-admission"}[whole-fragment proof] takes
the returning source suffix as evidence. At each reached addition,
{bpref "nat-fragment-call-replay"}[replay] recovers the actual
operands and response from that suffix. The local rule then applies
at staging. No target execution is needed for this argument.

Before freezing a contributor statement, settle the intended implementation
and Int model, the request/domain metadata policy, coverage beyond the pure
inventory, and initializer/effect clauses. These decisions remain open; the
chapter makes them reviewable without choosing a new global formal signature.

# Source evidence

`Fir/LeanIR/Runtime.lean` supplies requests, responses and {name Fir.LeanIR.Impure.ExternalImpl.Implements}`Implements`;
`Fir/LeanIR/Interpreter.lean` supplies staging and resumption.
`Fir/Validation/LCNF.lean` contains the decoders and actual handlers.
`Fir/Wasm/Concrete/ExternalCorrectness.lean` and
`IntegerAllocationCorrectness.lean` contain the reviewed Int model/cost.
`FirTalos/ConcreteRuntime.lean` supplies Nat/scalar responses;
`ConcreteCompilerCorrectness.lean` supplies the pure admission families;
`ConcreteResumableWasm.lean` supplies the quantified admission law.
The source audit maps wider branch and lazy-miss coverage.

The source objects at `38ecc9729` and `d2bf07a7e` retain the Nat handler and
conditional admission proof checkpoints. This chapter and the associated W6
nodes maintain their mathematical reading and remaining obligations.
