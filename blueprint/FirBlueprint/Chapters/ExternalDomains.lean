import Verso
import VersoManual
import VersoBlueprint
import FirBlueprint.Chapters.W6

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

One option preserves validation behavior and makes the W6 response, refinement
and cost model representation-aware. The alternative is an explicit
normalization bridge with proofs about observations and ownership. The former
is the review recommendation; W6/root own the decision. Its first acceptance
case is {InlineLean.lean}`Int.ofNat 0`, aligning response, heap effects, refinement and cost.
The published [validation encoder](https://github.com/ejgallego/lean-fir/blob/8f4222cb2b540b20020fd1c246da968e772295d6/Fir/Validation/LCNF.lean#L232) and
[W6 integer response](https://github.com/ejgallego/lean-fir/blob/8f4222cb2b540b20020fd1c246da968e772295d6/Fir/Wasm/Concrete/ExternalCorrectness.lean#L322) expose this difference. It prevents claiming
that the current contract covers validation; it does not refute the conditional
compiler theorem as stated.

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

# What remains at the compiler boundary

{bpref "nat-add-admission"}[] consumes an existing {name FirTalos.Concrete.ExternalCallShape}`ExternalCallShape`, decoded
Nat operands, a {name Fir.Wasm.AbiKind.tobject}`.tobject` result kind and equal parameter/argument ABI rows.
It derives the canonical response and constructs natural-result admission at
{name Fir.Wasm.Concrete.naturalAllocationBytes}`naturalAllocationBytes` applied to $`x+y`. The general call shape provides directional
argument refinement, which does not imply that row equality.

The stronger {bpref "nat-add-admission-from-call"}[call-based theorem] derives
the natural operands and their live decoding from the successful call already
stored in the {bpref "external-call-shape"}[call shape], once its name is
identified as `Nat.add`. The result kind and row equality remain explicit.

The {bpref "nat-fragment-call-shape"}[canonical call construction]
derives both rows from the retained external and the actual local
kinds. The {bpref "nat-add-site"}[broader question] includes sites
where only directional refinement is known. The global {bpref "external-admission"}[]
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

There are two proof-design routes. Keep admission at staging and derive the
natural domain from maintained semantic evidence, then apply handler
realization; or give staging a weaker interface and construct response evidence
at the actual external step. The latter changes shared proof interfaces and
requires review. Both routes must retain compiler metadata, representation and
resource conditions. Neither uses an unexplained future target execution as a
premise.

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
