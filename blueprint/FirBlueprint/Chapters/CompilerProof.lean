import Verso
import VersoManual
import VersoBlueprint
import FirBlueprint.Notation
import FirBlueprint.Chapters.W6
import FirBlueprint.Contracts.NaturalImport
import FirBlueprint.Contracts.BinaryImportReturn
import FirBlueprint.Targets.NatAddTargetCall
import FirBlueprint.Targets.NatAddProvider
import FirBlueprint.Targets.NatAddImmediateEntry
import FirBlueprint.Targets.NatAddPreservation
import FirBlueprint.Targets.NatAddFuel
import FirBlueprint.Targets.NatFragmentMonotone
import FirBlueprint.Targets.NatFragmentDomain
import FirBlueprint.Targets.NatFragmentRebind
import FirBlueprint.Targets.NatFragmentGuardedReturn
import FirBlueprint.Targets.NatFragmentBodyConverse
import FirBlueprint.RetainedInitializerScene
import FirBlueprint.Targets.NatAddCapture
import FirBlueprint.Targets.NatAddHygiene
import FirBlueprint.Targets.NatAddExternalABI
import FirBlueprint.Targets.NatAddSupported
import FirBlueprint.Targets.NatAddGeneratedCall
import FirBlueprint.Targets.NatAddGeneratedBody
import FirBlueprint.Targets.NatAddGeneratedModule
import FirBlueprint.Targets.NatAddValidationSignature
import FirBlueprint.Targets.NatAddValidationLocals
import FirBlueprint.Targets.NatAddValidationStack
import FirBlueprint.Targets.NatAddValidationMetadata
import FirBlueprint.Targets.NatAddValidationCache
import FirBlueprint.Targets.NatAddValidationShape
import FirBlueprint.Targets.NatAddValidationFunction
import FirBlueprint.Targets.NatAddValidatedBody
import FirBlueprint.Targets.NatAddValidatedModule
import FirBlueprint.Targets.SymbolicValidatorEquations
import FirBlueprint.Targets.NatAddRetention
import FirBlueprint.Targets.NatFragmentAcceptance
import FirBlueprint.Targets.NatFragmentPreservation
import FirBlueprint.Targets.CoreFragmentUniversal

open Verso.Genre Verso.Genre.Manual Informal
open Verso.Genre.Manual.InlineLean

#doc (Manual) "From the selected program to a compiler theorem" =>
%%%
tag := "compiler-proof"
%%%

The worked theorems derive paths for specific programs and blocks. A whole
selected-program preservation theorem must assemble them for every successful
source execution on the allowed input domain, including every operation and
intermediate state of that execution. We begin with that instance route, then
explain the finite simulation argument it can use.
The same mechanism becomes a general compiler theorem only when its admission
and preservation laws are derived uniformly from compilation.

Here compilation means the backend from supported final impure LCNF to Wasm.
The argument can be connected to changing upstream pipelines through their
final-LCNF contract and semantic correspondence. The source machine, supported
lowering, primitive and external laws, ownership invariant, ABI and resource
conditions used below must still match the produced program and its execution.

# From a selected program to the general compiler theorem
%%%
tag := "retained-example-boundary"
%%%

The initializer proof demonstrates that the execution relation can support a
real construction and return to an arbitrary related caller. We want to extend
this kind of reasoning across a selected program's actual code. Such a proof
would establish compiler correctness for that program on every allowed input,
while revealing which operation and preservation lemmas the general theorem
will need.

The {bpref "nat-add-compiler-preservation"}[fixed Nat.add proof] establishes
preservation for one actual capture. The
{bpref "nat-fragment-compiler-preservation"}[Nat fragment theorem] covers
every program in the canonical literal/add/return fragment. Stored compression
remains a separate application. The distinction between these proof tasks
determines which evidence each application needs.

The {bpref "core-fragment-universal-preservation"}[Core fragment theorem]
adds constructor cases, allocation, projection and direct calls, including
self-recursion. Its heap premise governs which values can cross the object
return ABI.

The {ref "fragment-atlas"}[fragment theorems] identify the source checks and
dynamic premises for jumps, mixed scalar ABIs, captured object programs,
arithmetic, Arrays and reuse. The {bpref "unified-end-to-end"}[unified theorem]
covers objects, scalars, jumps, arithmetic, reference counting and Arrays in
one {bpref "unified-execution-budget"}[execution derivation]. The
{bpref "unified-interpreter-bridge"}[converse] recovers this evidence from a
safe successful named run. In the forward direction the
{bpref "unified-named-execution"}[replay proof] realizes the derivation on
both machines. The {bpref "unified-showcase"}[mixed export] returns the
original 64-bit word after a recursive call. The {bpref "resident-nat-fragment"}[resident
linking theorem] and {bpref "nat-add-wasm-bytes"}[binary theorem] answer a
further question about which executable module supplies the operations.

:::table +header
*
  * Track
  * Available evidence and remaining work
*
  * Compiler preservation
  * For the {bpref "nat-add-compiler-preservation"}[fixed capture], the proof constructs the actual compiler outputs and relates every permitted successful source return to its export. The {bpref "nat-fragment-compiler-preservation"}[fragment theorem] extends this result to a finite sequence of Nat lets and charges for the whole body.
*
  * Source application properties
  * Reuse the {bpref "nat-add-capture-totality"}[captured Nat sum], {bpref "uint64-identity-named-source-return"}[captured identity return] and reviewed stored-compression roundtrip below when deriving application corollaries. Proving source totality again is not a compiler milestone.
*
  * Upstream Lean-to-LCNF correspondence
  * Connect an ordinary-Lean application theorem to the selected capture when needed. Structural capture/readback identity does not establish this semantic bridge.
:::

The Lean function
`Zip.Wasm.compressStored : ByteArray → ByteArray` produces DEFLATE stored
blocks using `Zip.Spec.DeflateStoredCorrect.deflateStoredPure`. There is already
a source roundtrip theorem: if $`\beta` is an arbitrary byte array and $`N`
is the decoder's output-size limit, then

$$`\begin{aligned}
&\forall\beta,N,\quad |\beta|\le N\Longrightarrow\\
&\operatorname{inflateReference}(\operatorname{compressStored}(\beta),N)
=\operatorname{ok}(\beta).
\end{aligned}`

Call this application property $`Q_{\mathrm{stored}}`. It says what the source
compression algorithm does. To obtain the corresponding statement for compiled
execution, we also need the compiler property
$`\FirSuccess{p_{\mathrm{stored}}}` for the captured final-LCNF program.
The initializer supplies a local family of compiler-semantic results,
$`Q_{\mathrm{init}}`, but it does not establish the whole-export property or
prove that the selected export reaches that block.

FIR's capture installs `RetainedRC2.program` as a closed impure program.
Checked lookup and body equations identify the initializer, and production
lowering reads back that same definition. Constructor re-quotation and
fresh-process readback establish structural identity of the capture. Relating
the original Lean source semantics to the captured program remains an
additional bridge. The capture's embedded expressions are data, unsupported
metadata is rejected, and its setup identity must be recorded when the toolchain
changes.

The present plan for {bpref "stored-export-instance"}[] constructs the semantic
facts needed by {bpref "conditional-return"}[] from this actual program and
its local proofs. The consumer's admission interface quantifies every supported
function and recursively validated current outcome of the program. This is
stronger than a law only about the selected entry's reached states, and the
local initializer proof is not a proof of that uniform law. The remaining code
needs operation coverage, producer/use-site representation facts and preservation
through nested heap misses. The {bpref "source-invariant-rooted-return"}[invariant
route] now supplies exact return once those laws and initialization are
proved for the chosen program.

These obligations motivate the {bpref "compiler-return-preservation"}[general
return-preservation theorem]. Its input contract must include independently
specified source validity and backend support, as well as the reviewed
invocation domain. Static package assembly alone does not justify those
semantic input conditions or imply the existing broader body property.
The general proof must derive compiler admission and maintain the representation
and heap facts internally. {bpref "successful-export-from-admission"}[] gives
the checked conditional repackaging for an explicit external specification;
{bpref "validated-return"}[] is a local assembly specialized to the draft
external specification. Both its {bpref "admission-closure-refuted"}[admission]
and {bpref "successful-export-refuted"}[return] statements are refuted.

The independent instance proof can guide those general constructions. When the
general theorem is available, the same fixed-program statement could instead
follow by specialization and discharge of its premises. Its input scope and
retained conditions would be unchanged. Computational checks can establish
closed equations about the code, export and successful compilation; semantic
behavior, related ByteArray entry data and finite resources still need their
own proofs or stated execution contracts.

A released-byte roundtrip goes further. It would compose the source roundtrip
with source-to-capture correspondence, the compiler instance and ByteArray
entry/result refinement, resident-helper and semantic-link refinement, and
encoding/release preservation for the exact artifact. The
{ref "proof-scope"}[evidence boundaries] describe those additional interfaces.
The successful-return property has a successful source run as its antecedent;
totality and complete failure coverage require further arguments. This selected
application is stored compression, rather than a theorem about Level-1 or all
DEFLATE implementations.

The source nomination is lean-zip `273d0d6cd9cab77c7f3489b0b0b1f6e543315d21`
with zip-common `4425bab1f9522307d77e8d485bc536149ba31c36`. The
[compression definition](https://github.com/kim-em/lean-zip/blob/273d0d6cd9cab77c7f3489b0b0b1f6e543315d21/Zip/Wasm/Stored.lean#L8)
and
[source roundtrip theorem](https://github.com/kim-em/lean-zip/blob/273d0d6cd9cab77c7f3489b0b0b1f6e543315d21/Zip/Spec/DeflateStoredCorrect.lean#L751)
were reviewed as Lean 4.33 source on 2026-10-05.
[The captured program](https://github.com/ejgallego/lean-fir/blob/f6850d79ff5a530ffa8bacbf804b6dfe95969912/Fir/Compiler/LCNF/retained-example/RetainedRC2.lean.in#L10)
identifies the final-LCNF object used by FIR. These are source and capture
references; no fresh external build, transitive-axiom audit or Blueprint
association of the lean-zip theorem is claimed here.

## From public inputs to the current proof interface
%%%
tag := "public-theorem-obligations"
htmlSplit := .never
%%%

The {bpref "compiler-return-preservation"}[intended public theorem] begins with
a program and meaningful input data. The existing
{name FirBlueprint.Contracts.P_success}`P_success` instead fixes a supported
compiled export and quantifies over a substantial entry frame. We must construct
the static package and state-specific frame facts, prove the installed
implementation laws separately, and account for the difference between a named
source invocation and execution starting at its body. Naming these obligations
does not discharge them.

:::definition "compiler-runtime-interface" (parent := "contracts") (owner := "w6") (tags := "open, statement-review") (uses := "external_request_protocol, source-runtime-model, abi-kinds-and-carriers, concrete-runtime-relation")
Fix semantic operation signatures $`\Sigma` and backend ABI $`B`. A proposed
primitive contract $`\mathcal R` assigns each operation an independent request
domain $`D_{\mathrm{op}}(q,s)`, response relation
$`\operatorname{Post}_{\mathrm{op}}(q,s,r)` and local resource demand
$`K_{B,\mathrm{op}}(q,s,r)`. The domain describes the operation's input data;
the postcondition describes its value, heap/cursor/world effects and permitted
ownership footprint. Interpreter event recording is specified separately from
the response. The demand describes allocation and other finite runtime needs.
These clauses contain no chosen handler, installation fact, compilation
equation, compiler admission or whole-program execution guarantee. Their
general formal interface remains open.

For source implementation $`I`, source conformance means that every actual
successful response on the specified operation domain satisfies
its fixed postcondition. It does not promise availability. For target
implementation $`J`, the proposed pair-indexed law
$`\operatorname{LocalRefines}_{\mathcal R}(J,I)` requires each actual successful
$`I` response satisfying $`\mathcal R` to be matched by $`J` on a related
request/state under the explicit local resource guard. The returned value,
effects and residual invariant remain related. Source conformance supplies
the response-contract premise; any availability needed by a readiness proof
is stated separately. Membership in a current domain is derived from typed
inputs and the source invariant, not from static checking alone. This law
mentions no compiled program, module, export
or global execution. It is an interface to prove, not a supplied target path.
:::

For Nat addition, {bpref "nat-add-input-domain"}[`NatAddInputs`] and
{bpref "nat-add-contract"}[`NatAddResponse`] already give the source domain and
canonical response independently of the dispatcher. Compiler declaration and
ABI checks supply metadata alignment; the source domain intentionally does
not inspect metadata. {bpref "nat-add-realization"}[The validation handler]
separately proves response conformance and availability on that domain.

The current `ExternalImpl.Implements` constrains successful responses globally
and provides no availability law. Two implementations independently satisfying
a nondeterministic postcondition need not make matching choices. The existing
{name FirTalos.Concrete.ConcreteExternalImpl.NaturalResultRefines}`NaturalResultRefines J I`
is a substantive implementation-pair law; factoring it through the proposed
abstract contract remains open. Its proof belongs to the runtime module,
separately from compiler validation.
For a concrete invocation, installation must select that same $`J`.
{name FirTalos.Concrete.resolveHosts}`resolveHosts` selects an external-call
wrapper reading `store.host.externals`;
the default initial store rejects externals. Resolution is therefore not an
installation or arithmetic-correctness theorem. `ResolvedHosts.spec` describes
that executable handler graph, rather than the independent arithmetic clause.
The general entry frame also
retains integer and scalar laws: prove those fields or review a narrower
consumer before omitting them. Resident implementation and linking remain a
further boundary.

### Keep the input domain independent of the proof

:::definition "compiler-invocation-domain" (parent := "frontier") (owner := "w6") (tags := "open, statement-review") (uses := "semantic-value-at-abi, concrete-state-relation, named-source-entry")
Specify allowed calls using the selected entry's semantic signature, argument
count, representation of the current arguments and heap, current ownership and
cache facts, and an explicit entry policy. For the first named-call theorem,
the selected code entry has positive arity and the argument list has exactly
that length. Target parameter words and source arguments denote the same data.
The domain contains no source evaluation, compiler admission, implementation
correctness law or certificate of future readiness. Resource bounds and
primitive-implementation laws are stated separately. Its precise Lean
formulation and comparison with the existing entry frame remain open.
:::

This definition separates the invocation's data from facts proved once about
the runtime implementation. The existing
{bpref "entry-frame-bundle"}[entry frame] combines both. We can use that frame
without redefining it, provided we explain where every field comes from.

:::theorem "compiler-entry-construction" (parent := "frontier") (owner := "w6") (tags := "open, statement-review") (uses := "compiler-invocation-domain, generated-declaration-row, lcnf-entry-condition")
From the reviewed invocation data and actual generated parameter/local row,
construct the source body environment, encoded target arguments and the
state-specific components of `LCNFEntryCondition`. Prove the required arity,
representation, ownership, cache and closure alignment. Combine these facts
with separately justified installed primitive laws and initial budget facts
to obtain the existing frame. No unexplained frame or compiler-admission
certificate may remain as an additional input to the application theorem.
:::
:::proof "compiler-entry-construction"
Enumerate the fields of the current frame. Classify each as an input-state
fact, a static consequence of compilation, or an implementation theorem.
Construct the first two classes from actual inputs and generated code; cite
proved implementation laws for the third. Compare both directions of the
proposed input-domain relation where possible and record rejected cases.
:::

A Nat-specific domain may be narrower than the entries quantified by
`P_success`. Establishing return preservation for that domain must therefore
have its own scoped statement. The formal definition of `P_success` and its
current conditional theorem remain unchanged. The
{bpref "nat-rooted-returning"}[returning-body proof] recovers the actual
operand facts from the given return. The
{bpref "nat-rooted-success"}[uniform Nat theorem] has
{bpref "nat-uniform-incompatible"}[incompatible premises].
The {bpref "nat-rooted-paid"}[invocation theorem] uses the
recovered operands and the caller's own reserve.

### Prove acceptance separately from preservation

Write $`\mathcal C_B(p,e)` for the actual lowering/adaptation pipeline and
selected export construction, including the fixed primitive-resolution policy.
This is schematic notation for those existing equations, not a new compiler.
For fixed signatures $`\Sigma` and backend profile $`B`, abbreviate the proposed
source and support judgments by $`V_\Sigma(p)` and $`S_B(p,\Sigma)`.
The entry predicate $`\operatorname{Eligible}_B(p,e)` is a finite source-side
test: lookup resolves $`e` to the chosen positive-arity code declaration and
its name follows the configured export convention. In the first Nat scope it
selects the binary code entry of `SourceProgram`; the actual capture fixes
$`e=e_+`. It contains no equation about a compiled output or successful
target lookup.

:::theorem "compiler-input-acceptance" (parent := "frontier") (owner := "w6") (tags := "open, statement-review") (uses := "compilation-source-contract, compilation-backend-domain, supported-export-package")
For every program in the reviewed source-valid and backend-supported domain,
and each selected entry allowed by the export policy, prove that the actual
pipeline succeeds and supplies its generated export package:
$$`V_\Sigma(p)\land S_B(p,\Sigma)\land\operatorname{Eligible}_B(p,e)
\quad\Longrightarrow\quad
\exists M,\hat e,A,\quad
\mathcal C_B(p,e)=\operatorname{ok}(M,\hat e,A).`
The fixed backend policy declares the resolution entries and signatures of
its primitive imports. This is static resolution, not semantic handler
availability. The output module and ABI are obtained from
this pipeline, before choosing invocation arguments. No semantic preservation
or runtime-implementation correctness follows just from this equation.
The first instance fixes the actual capture and its selected entry $`e_+`;
general entry-name eligibility remains part of the export-policy obligation.
:::
:::proof "compiler-input-acceptance"
The {bpref "nat-fragment-compiler-acceptance"}[canonical Nat fragment theorem]
derives the production support guard and the lowering, validation, adaptation
and resolution equations from independent source and backend requirements.
The general goal extends that argument to other supported constructs and
must establish the selected-export facts under its stated export policy.
:::

### Turn resource assumptions into usable conditions

:::theorem "compiler-resource-adequacy" (parent := "frontier") (owner := "w6") (tags := "open, statement-review") (uses := "compiler-invocation-domain, finite-runtime, address-space")
For a nominated fragment, define an explicit resource condition from its input
sizes, current heap/ownership and available target capacity, then prove it
bounds the actual operations on executions from those inputs. Account for
allocation bytes, finite reference-count headroom and any closure capacity
used by the fragment. Derive the resource obligations needed by its exact
return proof without assuming that all future target steps are safe. The
bound, its scope and its connection to the current consumer remain open.
:::
:::proof "compiler-resource-adequacy"
Calculate costs for the actual captured code and installed primitive behavior.
Preserve the remaining-budget relation along the source invariant. The
{bpref "address-space-zero"}[uniform address-space law] is impossible
as soon as an admitted advancing code step in its domain has positive
cost. Use a consumer scoped to the invocation for such programs.
The {bpref "box-local-preservation"}[boxing theorem] illustrates the
construction. Its {bpref "box-exact-outcome"}[sharp boundary] predicts
both success and exhaustion. Repeated {bpref "uint32-promotion-pressure"}[UInt32
calls] show why unchanged source heap size alone cannot bound the target.
Do not put readiness or the whole return theorem inside the resource condition.
:::

The existing execution contracts remain useful conditional interfaces. This
new obligation asks for a justified way to obtain the needed resource facts
for a concrete workload. In particular, two arbitrary mathematical naturals
need not fit one fixed finite Wasm memory; the Nat example must state its
representation and capacity bounds and exhibit inputs satisfying them.
For the one-add capture,
{name Fir.Wasm.Concrete.naturalAllocationBytes}`naturalAllocationBytes(a+b)`
is a result-allocation demand candidate. Turning it into a sufficient
invocation condition still
requires the actual allocator/frontier invariant, address-space budget,
operand representation and numeric conditions, then a proof of the execution
consumer's full resource laws. The expression alone is not that proof; any
cost of constructing the input heap is separate.
A longer valid literal/add spine can allocate for an unused literal such as
$`2^{31}` and then return $`0+0`, so whole-fragment demand must include
intermediate allocations even when the final result is small.

### Connect the named call to the body without losing state

:::theorem "compiler-named-entry-bridge" (parent := "frontier") (owner := "w6") (tags := "open, statement-review") (uses := "compiler-invocation-domain, named-source-entry, lcnf-entry-condition, return-post, concrete-export-termination")
For an exactly saturated positive-arity code entry in the actual compiled
program, connect the named source invocation to its correctly bound body
state. Transport a body-level return theorem on the same input domain to the
selected Wasm export, preserving the full final-runtime relation and the
export-selected ABI. Prove the declaration lookup, parameter binding and
absence of an extra cache/apply continuation at this entry boundary.
:::
:::proof "compiler-named-entry-bridge"
Use the actual named-call arity rules and generated parameter layout. The
{bpref "uint64-identity-named-source-return"}[identity entry proof] is a checked
example of this route, not a proof for every body. Keep all source runtime
fields in the bridge; agreement of the projected observation alone is weaker.
:::

:::definition "nullary-entry-compatibility" (parent := "frontier") (owner := "w6") (tags := "open, statement-review") (uses := "nullary_cache_semantics, named-source-entry, return-post")
Specify a source/target public entry policy for nullary calls that agrees on
cache lookup, result publication and persistence. A body-only export need not
implement the named source call's cache protocol. Extending the public theorem
to these entries requires a matching implementation and a full-runtime
refinement proof, or a separately reviewed change of observation contract.
No such extension or contract change is selected here.
:::

The {bpref "literal42-named-runtime-incompatibility"}[literal counterexample]
already rules out silently identifying these two entry protocols under the
current full-runtime relation. Its
{bpref "literal42-named-observation-diagnostic"}[equal projected observations]
do not repair that mismatch. The first named-call domain therefore excludes
nullary public entries while retaining the existing literal body theorem.
For the unified fragment the {bpref "unified-cold-export"}[general
incompatibility theorem] now covers every admitted nullary code entry
under its invocation conditions. The {bpref "unified-cached-option"}[boxed
Option] also distinguishes the projected observations. Internal nullary
calls still need their ordinary cache and persistence proofs.

### The first arithmetic endpoint

The {bpref "nat-add-capture"}[actual capture] fixes $`p_+` and its selected
two-argument entry $`e_+`. Its
{bpref "nat-add-capture-shape"}[checked shape] is one binary `Nat.add` let
followed by return, with borrowed parameters in both declarations and no RC
instructions. It fits the {bpref "nat-fragment-source-rules"}[proposed
fragment] with no literal lets. The
{ref "nat-add-capture-walkthrough"}[capture walkthrough] separates these
structural and source-execution facts from the open backend and invocation
obligations.

:::theorem "nat-add-capture-totality" (parent := "frontier") (owner := "w6") (uses := "nat-add-capture-result, nat-add-input-domain, named-source-entry, executable_evaluation") (lean := "FirBlueprint.Targets.natAddCapturedExecution") (autoDeps := false)
Fix a source runtime $`r`, argument values $`u,v` and naturals $`a,b`. The only
premises are the two source-decoder relations
$$`\operatorname{NatArg}(r,u,a)\quad\text{and}\quad
\operatorname{NatArg}(r,v,b),`
where $`\operatorname{NatArg}` is
{name FirBlueprint.Targets.NatArgument}`NatArgument`. Start by invoking $`e_+`
by name in $`p_+` with exactly those two values and runtime $`r`. Let
$`\sigma_+`, $`r_+` and $`w_+` be the canonical final state, runtime and value
specified by the {bpref "nat-add-capture-result"}[capture's result functions]. Then
{name Fir.LeanIR.Impure.ExecSteps}`ExecSteps` for the actual validation
external implementation takes exactly five transitions to $`\sigma_+`.
The next `executeStep` is `.done (observe σ₊ (.returned w₊))`, and
$$`\operatorname{NatArg}(r_+,w_+,a+b).`
Thus the named source call returns the sum, including for heap-backed or
aliased operands. No successful-handler, source-execution, freshness, ABI,
compiler-admission, target-resource or future-readiness premise is supplied.
:::
:::proof "nat-add-capture-totality" (uses := "nat-add-capture-shape, nat-add-capture-entry-staging, nat-add-realization")
Compose the checked named-entry and call-staging steps. Actual external
declaration lookup constructs the request with its retained parameter/result
types and the two supplied values. The two `NatArgument` premises establish
the handler domain; the checked validation-handler theorem supplies its
canonical response. Request invocation, handler execution and resumption form
one executable transition. Restore the saved caller and bind the result, then
execute its return: these are the fourth and fifth transitions. Final
inspection observes the returned value. The canonical literal result denotes
the sum independently of whether allocation preserves old heap cells.
:::

:::definition "source-heap-freshness" (parent := "contracts") (owner := "w6") (uses := "source-runtime-model") (lean := "FirBlueprint.Targets.SourceHeapFresh") (autoDeps := false)
`SourceHeapFresh r` means that the keys in the source heap list are distinct
and every stored key is strictly below `r.nextLocation`. This includes dead
cells. It is a current source-allocation invariant: a new cell at the cursor
cannot shadow any old heap entry. It imposes no concrete layout, ownership or
reference-count condition.
:::

:::theorem "nat-add-capture-preservation" (parent := "execution") (owner := "w6") (uses := "nat-add-capture-result, nat-add-input-domain, source-heap-freshness") (lean := "FirBlueprint.Targets.natAddCapturedPreservation") (autoDeps := false)
Fix an initial runtime $`r` and two argument values denoting naturals under
`NatArgument`; additionally assume `SourceHeapFresh r`. In the corresponding
canonical final runtime $`r_+`, every old
successful `findCell?` lookup returns exactly the same cell, including its
payload, reference count, persistence and liveness. Every old successful
`getLiveCell` lookup is also preserved. Both input values still denote their
original naturals under `NatArgument`, and `SourceHeapFresh r₊` holds. This
preserves all old cells, not only the two operands; it does not assert that
the heap list itself is unchanged when the sum needs allocation. This is
source-heap preservation, not refinement of a compiled Wasm execution.
:::
:::proof "nat-add-capture-preservation"
Split on whether the sum fits the source tagged range. In the tagged case,
the heap and allocation cursor are unchanged. Otherwise, allocation adds one
live natural cell at the old cursor and increments that cursor. Every old
key is strictly smaller, so every old successful lookup, and hence each
operand's live natural decoding, is preserved. Distinct keys and the cursor
bound also hold for the extended heap. No handler-success premise is used.
:::

:::theorem "nat-add-capture-runtime-effects" (parent := "execution") (owner := "w6") (uses := "nat-add-capture-result, source-runtime-model") (lean := "FirBlueprint.Targets.natAddCapturedRuntimeEffects") (autoDeps := false)
For any runtime, argument values and two naturals, the canonical final-runtime function
retains the initial globals and world. Its trace is exactly the initial trace
with one event appended: name `Nat.add`, arguments the two supplied values,
and result the canonical sum value. These equations require neither decoded
arguments nor freshness. Together with the execution theorem, they describe
the actual successful call's effects; heap preservation has the separate
freshness premise above.
:::
:::proof "nat-add-capture-runtime-effects"
Reduce the canonical natural response and external-resumption runtime fields.
Globals and world are retained, and resumption appends the single event.
:::

:::theorem "nat-add-capture-static-checks" (parent := "compiler") (owner := "w6") (uses := "nat-add-capture, wasm-support-check, abi-kinds-and-carriers") (lean := "FirBlueprint.Targets.natAddClosureFlow, FirBlueprint.Targets.natAddReuseCapacity, FirBlueprint.Targets.natAddExternalParameterRetention") (autoDeps := false)
For the actual captured $`p_+`, both
{name Fir.Wasm.closureFlowSafeProgram}`closureFlowSafeProgram` and
{name Fir.Wasm.reuseCapacitySafeProgram}`reuseCapacitySafeProgram` return
`true`. For each of the two actual parameters of the retained `Nat.add`
external, {name Fir.Wasm.erasedOnlyParameter}`erasedOnlyParameter` returns
`false`. These are three capture-specific production check equations.
This structural erasure flag is false for every external parameter, including
a raw `void` parameter; it alone does not identify the physical lane. Declared
ABI classification and the source entry's parameter flags remain separate.
:::
:::proof "nat-add-capture-static-checks" (uses := "nat-add-capture-shape")
Reduce the retained declaration array and call/return shape. The production
closure-flow and reuse checks accept this body, which constructs no closure or
reuse token. The structural erasure flag returns false directly for an
external value, without entering the source-code forwarding traversal.
:::

:::theorem "nat-add-canonical-type-recognition" (parent := "frontier") (owner := "w6") (tags := "proof-interface") (uses := "abi-kinds-and-carriers") (lean := "Fir.Wasm.abiKind?_tobject, Fir.Wasm.erasedParameterSinkType_tobject") (autoDeps := false)
For the canonical impure type
{name Lean.Compiler.LCNF.ImpureType.tobject}`tobject`,
{name Fir.Wasm.abiKind?}`abiKind?` returns `.ok (some .tobject)`, and
{name Fir.Wasm.erasedParameterSinkType}`erasedParameterSinkType` returns `false`.
The first supplies the declared ABI; the second rules out a raw erased sink
when classifying the captured source parameters.
:::
:::proof "nat-add-canonical-type-recognition"
The production recognizer reduces the canonical constant to `.tobject`.
The sink check uses that classification and reduces to `false`.
:::

:::theorem "expression-scope-from-empty" (parent := "compiler") (owner := "w6") (uses := "lcnf-hygiene-check") (lean := "FirBlueprint.Targets.exprScoped_of_empty") (autoDeps := false)
For any Lean expression `expr`, if the production check
`exprScoped [] expr = true` holds, then `exprScoped scope expr = true` for
every variable scope `scope`.
:::
:::proof "expression-scope-from-empty"
An accepted empty scope means every collected free variable belongs to the
empty list, so the collector's free-variable array has no members. Its
membership check therefore succeeds in every scope. This argument treats the
production collector's output abstractly; it needs no equation for its traversal.
:::

:::theorem "nat-add-type-scope" (parent := "frontier") (owner := "w6") (uses := "lcnf-hygiene-check") (lean := "FirBlueprint.Targets.natAddObjectScoped") (autoDeps := false)
For every source variable scope `scope`, prove
`Fir.LeanIR.ImpureHygiene.exprScoped scope LCNF.ImpureType.tobject = true`.
This supplies the annotation-scope checks for both captured signatures and
the retained let; it makes no ABI-classification claim.
:::
:::proof "nat-add-type-scope" (uses := "lcnf-hygiene-check")
The production expression-scope check accepts a constant in every scope.
Apply that equation to the canonical object type.
:::

:::theorem "nat-add-hygiene-of-type-scope" (parent := "compiler") (owner := "w6") (tags := "conditional") (uses := "nat-add-capture, lcnf-hygiene-check") (lean := "FirBlueprint.Targets.natAddDeclarationHygienic, FirBlueprint.Targets.natAddExternalDeclarationHygienic, FirBlueprint.Targets.natAddImpureHygienic") (autoDeps := false)
Assume the closed equation
`exprScoped [] LCNF.ImpureType.tobject = true`. Then both actual captured
declarations pass `declHygienic`, and the program satisfies
`natAddProgram.ImpureHygienic`. Its declaration names are
also checked distinct without this premise, so
{name FirBlueprint.Targets.natAddCheckedImpureProgram}`natAddCheckedImpureProgram`
constructs a checked impure program from that same single equation.
:::
:::proof "nat-add-hygiene-of-type-scope" (uses := "nat-add-capture-shape, expression-scope-from-empty")
The captured binder arrays pass the production uniqueness checks. Their
actual call operands and return are in scope, and all parameter, result and
let annotations are the canonical object type. Extend the assumed empty-scope
check to those scopes and combine both declarations' hygiene equations.
No ABI-classification or support premise is used. The premise is exactly the
closed instance of the checked {bpref "nat-add-type-scope"}[type-scope obligation];
this conditional consumer does not prove that equation.
:::

:::theorem "nat-add-direct-external-uses" (parent := "compiler") (owner := "w6") (uses := "nat-add-capture") (lean := "FirBlueprint.Targets.natAddLeftExternalUse, FirBlueprint.Targets.natAddRightExternalUse") (autoDeps := false)
Each actual source operand has a checked
{name FirBlueprint.Targets.DirectExternalUse}`DirectExternalUse` witness.
Lookup of `Nat.add` returns the retained external, and the left and right
operands occupy its first and second parameter/argument pairs in
`(target.params.extract 0 args.size).zip args`. These are unconditional
positional witnesses, independent of type recognition and the transitive
erasure traversal.
:::
:::proof "nat-add-direct-external-uses" (uses := "nat-add-capture-shape")
Use the actual lookup, external value and two captured parameter arrays.
Each record checks the exact pair containing `.fvar tracked`; no operand or
program is replaced. Under the separate canonical non-sink equation,
{name FirBlueprint.Targets.natAddOperandsRejectRawErasure}`natAddOperandsRejectRawErasure`
also rejects the raw per-argument all-check for each operand. That conditional
raw check does not evaluate the production transitive traversal.
:::

:::theorem "direct-external-use-blocks-universal-erasure" (parent := "frontier") (owner := "w6") (uses := "abi-kinds-and-carriers") (lean := "Fir.Wasm.directExternalUseBlocksUniversalErasure") (autoDeps := false)
For a leading let with value `.fap name args`, suppose lookup returns an external
`target` and `(param, .fvar tracked)` occurs in
`(target.params.extract 0 args.size).zip args`. If
`erasedParameterSinkType param.type = false`, then
`fvarUsesOnlyAtErasedParameters program tracked (.let decl continuation) = false`.
:::
:::proof "direct-external-use-blocks-universal-erasure"
The matched variable occurs at a non-sink external parameter. In the
production traversal, that pair makes the universal use check false before
checking the continuation.
:::

:::theorem "nat-add-retention-of-direct-external-use-rule" (parent := "compiler") (owner := "w6") (tags := "conditional") (uses := "nat-add-capture, abi-kinds-and-carriers") (lean := "FirBlueprint.Targets.natAddOperandsRetainedOfDirectExternalUseRule") (autoDeps := false)
Assume the
{bpref "direct-external-use-blocks-universal-erasure"}[direct external-use law]
and `erasedParameterSinkType LCNF.ImpureType.tobject = false`.
Then both actual source entry parameters satisfy
`erasedOnlyParameter natAddProgram natAddDeclaration parameter = false`.
This checked implication leaves the law and canonical non-sink equation as
explicit premises; it needs no ABI-classification or support premise.
:::
:::proof "nat-add-retention-of-direct-external-use-rule" (uses := "nat-add-direct-external-uses, nat-add-capture-shape")
Apply the assumed production rule to each checked pair in the actual named
call. The canonical non-sink premise applies to both target annotations.
Each resulting false universal-use conjunct makes the source parameter's
structural erasure flag false, without examining the forwarding conjunct.
:::

:::theorem "nat-add-entry-parameter-retention" (parent := "frontier") (owner := "w6") (uses := "nat-add-capture, abi-kinds-and-carriers") (lean := "FirBlueprint.Targets.natAddOperandsRetained") (autoDeps := false)
For each actual entry parameter `natAddLeftParameter` and
`natAddRightParameter`, prove
`erasedOnlyParameter natAddProgram natAddDeclaration parameter = false`.
These are the two source-entry retention equations; the checked external
retention equations concern different parameters.
:::
:::proof "nat-add-entry-parameter-retention" (uses := "direct-external-use-blocks-universal-erasure, nat-add-canonical-type-recognition, nat-add-retention-of-direct-external-use-rule") (uses_intent := "technical")
Apply the production external-use rule to the two captured argument
positions. Each supplying parameter has the canonical non-sink type.
:::

:::theorem "nat-add-parameter-classification" (parent := "frontier") (owner := "w6") (uses := "nat-add-capture, abi-kinds-and-carriers") (lean := "FirBlueprint.Targets.NatAddRun.parameters") (autoDeps := false)
For the actual $`p_+`,
{name Fir.Wasm.declarationParameterKinds?}`declarationParameterKinds?` returns
`some #[.tobject, .tobject]` for each of `natAddDeclaration` and
`natAddExternalDeclaration`. These exact rows are inputs to declaration
support and lowering, not extra certificates for an invocation caller.
:::
:::proof "nat-add-parameter-classification" (uses := "nat-add-canonical-type-recognition, nat-add-entry-parameter-retention, nat-add-external-parameters-of-canonical-abi, nat-add-capture-shape") (uses_intent := "technical")
Use both retention equations to keep the entry parameters and
classify their declared types. Apply the conditional external-row
theorem to the same canonical ABI equation.
:::

:::theorem "nat-add-external-parameters-of-canonical-abi" (parent := "compiler") (owner := "w6") (tags := "conditional") (uses := "nat-add-capture, abi-kinds-and-carriers") (lean := "FirBlueprint.Targets.natAddExternalParameterKindsOfCanonicalAbi") (autoDeps := false)
Assume `abiKind? LCNF.ImpureType.tobject = .ok (some .tobject)`.
Then `declarationParameterKinds? natAddProgram natAddExternalDeclaration`
returns `some #[.tobject, .tobject]`. This uses only the ABI part of the checked
{bpref "nat-add-canonical-type-recognition"}[canonical-recognition obligation],
with no erased-sink equation or source-entry retention premise.
:::
:::proof "nat-add-external-parameters-of-canonical-abi" (uses := "nat-add-capture-shape, nat-add-capture-static-checks")
The actual external parameter annotations are canonical `tobject`. The
checked external retention equations take the production classifier's
non-erased branch for both parameters.
:::

:::theorem "nat-add-effective-result" (parent := "frontier") (owner := "w6") (uses := "nat-add-capture, abi-kinds-and-carriers") (lean := "FirBlueprint.Targets.NatAddRun.result") (autoDeps := false)
For each of `natAddDeclaration` and `natAddExternalDeclaration`,
{name Fir.Wasm.effectiveDeclarationResultKind?}`effectiveDeclarationResultKind?`
returns `some .tobject`. This establishes the production result selection used
by the actual call and declaration lowering.
:::
:::proof "nat-add-effective-result" (uses := "nat-add-canonical-type-recognition, nat-add-external-result-of-canonical-abi, nat-add-capture-shape") (uses_intent := "technical")
The effective result of the actual let and return reduces by
definition. Apply the conditional external result theorem with
the canonical object classifier.
:::

:::theorem "nat-add-external-result-of-canonical-abi" (parent := "compiler") (owner := "w6") (tags := "conditional") (uses := "nat-add-capture, abi-kinds-and-carriers") (lean := "FirBlueprint.Targets.natAddExternalResultKindOfCanonicalAbi") (autoDeps := false)
Assume `abiKind? LCNF.ImpureType.tobject = .ok (some .tobject)`.
Then `effectiveDeclarationResultKind? natAddExternalDeclaration = some .tobject`.
The canonical ABI premise follows from the checked
{bpref "nat-add-canonical-type-recognition"}[recognition obligation].
:::
:::proof "nat-add-external-result-of-canonical-abi" (uses := "nat-add-capture-shape")
The retained declaration is external and its result annotation is canonical
`tobject`, so production result selection returns its declared ABI directly.
The private straight-line code traversal is not needed for this external.
:::

:::theorem "nat-add-external-import-of-canonical-abi" (parent := "compiler") (owner := "w6") (tags := "conditional") (uses := "nat-add-capture, abi-kinds-and-carriers") (lean := "FirBlueprint.Targets.natAddExternalImportOfCanonicalAbi") (autoDeps := false)
Assume `abiKind? LCNF.ImpureType.tobject = .ok (some .tobject)`.
Then `externalImport natAddExternalDeclaration` succeeds with key
`.external Nat.add`, module `lean.extern`, item `(Nat.add).toString` for the
Lean name `Nat.add`, parameter ABI
`#[.tobject, .tobject]` and result ABI `#[.tobject]`. Its retained source types
are those two canonical object parameters and canonical object result.
The kernel equation retains this name-to-string expression; the executable
check reports its spelling as `"Nat.add"`.
The {bpref "nat-add-canonical-type-recognition"}[ABI theorem] supplies
the premise. The runtime implementation is chosen separately.
:::
:::proof "nat-add-external-import-of-canonical-abi" (uses := "nat-add-capture-shape")
Reduce production import construction at the captured name and type fields,
using the assumed canonical ABI equation. Source metadata `all: lean_nat_add`
is retained by the capture; the Wasm item is obtained from the distinct
semantic name `Nat.add` by `Name.toString`.
:::

:::theorem "nat-add-external-support-of-canonical-abi-and-scope" (parent := "compiler") (owner := "w6") (tags := "conditional") (uses := "nat-add-capture, wasm-support-check") (lean := "FirBlueprint.Targets.natAddExternalSupportedOfCanonicalAbiAndScope") (autoDeps := false)
Assume `abiKind? LCNF.ImpureType.tobject = .ok (some .tobject)` and
`exprScoped [] LCNF.ImpureType.tobject = true`. Then
`supportedDecl natAddProgram natAddExternalDeclaration = true`.
These premises follow from {bpref "nat-add-canonical-type-recognition"}[]
and {bpref "nat-add-type-scope"}[].
:::
:::proof "nat-add-external-support-of-canonical-abi-and-scope" (uses := "nat-add-capture-shape, nat-add-hygiene-of-type-scope, nat-add-capture-static-checks")
The captured external has distinct binders and parameter identifiers. Its
declaration-hygiene equation and checked retention facts supply the structural
checks. Unfold parameter classification using the canonical ABI premise;
its external value has no code body to check.
:::

:::theorem "object-result-selector-compatible" (parent := "compiler") (owner := "w6") (uses := "abi-kinds-and-carriers, wasm-support-check") (lean := "FirBlueprint.Targets.tobjectResultCompatible") (autoDeps := false)
For any impure declaration `decl`, if
`abiKind? decl.type = .ok (some .tobject)`, then
`resultKindCompatible (some .tobject) (effectiveDeclarationResultKind? decl) = true`.
This is a compatibility equation, not an exact result-kind equation.
:::
:::proof "object-result-selector-compatible"
Inspect the production selector's branches. An external retains its declared
object result. A code declaration either retains that result or selects a
compatible refinement. Inspecting the possible kinds proves compatibility
without evaluating the private straight-line traversal.
:::

:::theorem "nat-add-support-of-canonical-abi-scope-and-retention" (parent := "compiler") (owner := "w6") (tags := "conditional") (uses := "nat-add-capture, wasm-support-check") (lean := "FirBlueprint.Targets.natAddWasmSupportedOfCanonicalAbiScopeAndRetention") (autoDeps := false)
Assume `abiKind? LCNF.ImpureType.tobject = .ok (some .tobject)`,
`exprScoped [] LCNF.ImpureType.tobject = true`, and the two entry equations
`erasedOnlyParameter natAddProgram natAddDeclaration parameter = false`
for `natAddLeftParameter` and `natAddRightParameter`.
Then `WasmSupported natAddProgram` holds. These four premises follow from
{bpref "nat-add-canonical-type-recognition"}[canonical ABI recognition],
{bpref "nat-add-type-scope"}[type scope] and
{bpref "nat-add-entry-parameter-retention"}[entry retention].
No exact entry effective-result equation is assumed.
:::
:::proof "nat-add-support-of-canonical-abi-scope-and-retention" (uses := "nat-add-capture-shape, nat-add-capture-static-checks, nat-add-hygiene-of-type-scope, nat-add-external-support-of-canonical-abi-and-scope, object-result-selector-compatible")
Canonical ABI recognition fixes the declared object lanes; the closed scope
equation supplies annotation hygiene. The two entry-retention equations fix
its production local kinds, while the external's checked retention fixes its
lanes. Check the actual binary named call against the external row, bind its result and check
the return. Selector compatibility supplies the expected-result check
without an exact entry result-kind premise. Combine both declarations'
support with the checked closure-flow and reuse-capacity equations.
This proves the production support guard under the four stated inputs;
lowering, symbolic validation and runtime refinement remain separate results.
:::

:::theorem "nat-add-supported-lowering" (parent := "frontier") (owner := "w6") (tags := "proof-interface") (uses := "nat-add-capture, wasm-support-check") (lean := "FirBlueprint.Targets.natAddSupportedLowering") (autoDeps := false)
The actual captured $`p_+` satisfies `WasmSupported p₊`. There is a symbolic
module $`S` such that the production
{name Fir.Wasm.lowerSupported}`lowerSupported` satisfies
`lowerSupported p₊ = .ok S`.
The output is the actual production result. Retain its production cache-name
table; no cache-emptiness certificate is part of this statement.
:::
:::proof "nat-add-supported-lowering" (uses := "nat-add-canonical-type-recognition, nat-add-type-scope, nat-add-entry-parameter-retention, nat-add-support-of-canonical-abi-scope-and-retention, nat-add-cache-collector-empty, nat-add-capture-shape") (uses_intent := "technical")
The ABI, scope and retention equations give production support. The compiler
then emits the binary call and return using the computed parameter and local
rows. If the result selector yields a kind, lowering uses it. Otherwise
lowering uses the declared object kind. Both branches yield a symbolic
module with the computed cache table.
:::

The entry calls `Nat.add` on its two parameters and returns the result. We can
trace that call through the compiler by examining what each successful
compilation step puts in the returned module.

::::theorem "nat-add-generated-instructions" (parent := "compiler") (owner := "w6") (tags := "conditional") (uses := "nat-add-capture") (lean := "FirBlueprint.Targets.natAddCallInstructionsOfCompileLetValue, FirBlueprint.Targets.natAddBodyOfCompileCode") (autoDeps := false)
Fix any production context `C` with `C.program = natAddProgram`. If
`compileLetValue C natAddCall = .ok instructions`, then `instructions` is
exactly the first three instructions below. If
`compileCode C (.let natAddCall (.return natAddCall.fvarId)) = .ok instructions`,
then `instructions` is the full six-instruction list
{name FirBlueprint.Targets.natAddSymbolicBody}`natAddSymbolicBody`.
Here `x` and `y` name the captured parameters, and `z` names the let-bound result.

:::table +header
*
  * Instruction
  * Role in the generated body
*
  * `localGet x`
  * Read the left parameter onto the operand stack.
*
  * `localGet y`
  * Read the right parameter onto the operand stack.
*
  * `call (.declaration Nat.add)`
  * Call the named addition declaration with those operands.
*
  * `localSet z`
  * Bind the returned value to the captured result local.
*
  * `localGet z`
  * Read that local as the function's return value.
*
  * `ret`
  * Return the value to the caller.
:::

No canonical ABI, operand-erasure or support equation is assumed in addition
to each successful compilation equation.
::::
:::proof "nat-add-generated-instructions" (uses := "nat-add-capture-shape, nat-add-capture-static-checks")
A successful call compilation has already classified the let-bound result as
a value. Both external parameter annotations are the same expression as that
result annotation, so both take the value-carrying branch of the argument
compiler. Each variable therefore compiles to a local read. The named call
follows the two reads. Compiling the enclosing let binds the result to `z`,
and the source return reads `z` and returns it.
:::

:::theorem "nat-add-generated-module" (parent := "compiler") (owner := "w6") (tags := "conditional") (uses := "nat-add-capture") (lean := "FirBlueprint.Targets.natAddGeneratedModuleOfLowerSupported") (autoDeps := false)
Let `S` be any symbolic module satisfying
`lowerSupported natAddProgram = .ok S`. The module has a function `F` and an import
`imp` with the following properties.

- `S.functions = #[F]`, `F.name = natAddDeclaration.name`, and
  `F.body = natAddSymbolicBody`, the
  {bpref "nat-add-generated-instructions"}[six instructions above].
- `externalImport natAddExternalDeclaration = .ok imp`,
  `S.imports = #[imp]`, and `imp.key = .external Nat.add`.
- `S.runtimeOperations = #[]` and `S.exports = #[natAddDeclaration.name]`.

The import is calculated from the captured external declaration itself. The
module's initializer table is a separate field.
:::
:::proof "nat-add-generated-module" (uses := "nat-add-capture-shape, nat-add-generated-instructions")
Extract ordinary production lowering from the successful supported-lowering
equation. The captured two-declaration array contains one code declaration,
which supplies its generated function row, and one external declaration,
whose import construction must succeed. Apply the instruction theorem to
the row's compilation equation. Those instructions contain no runtime
operations, so the runtime import prefix is empty and only the actual
external import remains. Production module construction fixes the empty
runtime-operation metadata and the sole function-name export.
:::

The {bpref "nat-add-validation-iff-cache-empty"}[validation theorem] and the
{bpref "nat-runtime-implementation"}[addition provider] use this same import.
The {bpref "nat-add-supported-lowering"}[fixed-capture lowering theorem]
supplies the output used here.

The symbolic validator inspects module identities, semantic call signatures,
local and label lookups, and operand-stack kinds. Invocation executes the
instructions with concrete arguments, a store and an installed external
implementation. The following facts address parts of the static check.

:::theorem "nat-add-validation-call-signature" (parent := "compiler") (owner := "w6") (tags := "conditional") (uses := "nat-add-capture, symbolic-module-validation, abi-kinds-and-carriers") (lean := "FirBlueprint.Targets.natAddIndexedCallSignatureOfLowerSupported, FirBlueprint.Targets.natAddIndexedCallSignatureOfCanonicalAbi") (autoDeps := false)
Suppose `lowerSupported natAddProgram = .ok S`. There is an import `imp`
with `externalImport natAddExternalDeclaration = .ok imp` such that the
production indexed lookup
`S.checkIndex.callSignature? (.declaration Nat.add)` returns `some imp.signature`.
If also `abiKind? LCNF.ImpureType.tobject = .ok (some .tobject)`, that lookup
returns exactly the signature with parameters `#[.tobject, .tobject]` and
results `#[.tobject]`. The extra canonical equation follows from the
{bpref "nat-add-canonical-type-recognition"}[ABI-recognition obligation].
:::
:::proof "nat-add-validation-call-signature" (uses := "nat-add-generated-module, nat-add-external-import-of-canonical-abi")
The generated module contains only the captured function and actual external
import, with distinct declaration names. Building its production index
therefore selects that import for `Nat.add`. For the exact lanes, combine
this lookup with the conditional external-import ABI equation.
:::

:::theorem "nat-add-validation-local-rows" (parent := "compiler") (owner := "w6") (tags := "conditional") (uses := "nat-add-capture, symbolic-module-validation, abi-kinds-and-carriers") (lean := "FirBlueprint.Targets.natAddGeneratedLocalRowsOfLowerSupported, FirBlueprint.Targets.natAddValidatorLocalRowsOfCanonicalAbi, FirBlueprint.Targets.natAddValidatorLocalIndexOfRows") (autoDeps := false)
Successful lowering to `S` alone fixes the sole function's two parameter
identifiers and single result-local identifier. Their kinds satisfy the
actual `checkedDeclarationParamKind` and `effectiveLetValueKind` success
equations; the function's result row follows the production result selector
and its `resultKinds` fallback.
Assume additionally
`abiKind? LCNF.ImpureType.tobject = .ok (some .tobject)`.
Then its sole generated function has the two captured parameter
identifiers, each at `.tobject`, and exactly the fresh result local, also at
`.tobject`. Its result row is `#[returnKind]` for a kind satisfying
`AbiKind.tobject.leanCompatible returnKind = true`.
The local index built by production validation from those parameter/local
rows finds all three identifiers at `some .tobject`.
:::
:::proof "nat-add-validation-local-rows" (uses := "nat-add-capture-shape, nat-add-generated-module, nat-add-generated-instructions, nat-add-external-result-of-canonical-abi, object-result-selector-compatible")
Invert successful parameter insertion, local collection and named-call kind
refinement at the captured body. Successful argument compilation excludes
erased input lanes, so canonical classification fixes both parameter kinds.
The external's result fixes the bound local, and production result selection
supplies the compatible singleton return row. Distinct captured identifiers
then make the actual folded local index recover each kind.
:::

:::theorem "nat-add-validation-stack-operands" (parent := "compiler") (owner := "w6") (tags := "conditional") (uses := "nat-add-capture, symbolic-module-validation, abi-kinds-and-carriers") (lean := "FirBlueprint.Targets.natAddValidationStackOperands, FirBlueprint.Targets.natAddGeneratedValidationStackOfCanonicalAbi") (autoDeps := false)
Assume `lowerSupported natAddProgram = .ok S` and canonical object ABI
recognition. The actual singleton function `F`, with its captured six-instruction
body, supplies the production indexed context
{name FirBlueprint.Targets.natAddValidatorContext}`natAddValidatorContext S F`.
Its three local lookups return `some .tobject`, and its `Nat.add` call lookup
returns the binary object signature. The production stack primitives consume
the two call operands with no remainder, consume the call result at its local
assignment with no remainder, and satisfy
`stackMatches [.tobject] F.results.toList = true`.
The result row is a compatible singleton; it need not be assumed exactly
`#[.tobject]`. The generic operand lemma works for any common local/call kind
with a compatible singleton return kind.
:::
:::proof "nat-add-validation-stack-operands" (uses := "nat-add-generated-module, nat-add-validation-call-signature, nat-add-validation-local-rows")
Identify the same singleton function in the generated-module and local-row
results. Its actual folded local index and module call index supply the
lookups. Specialize the generic operand lemma to `.tobject` and the compatible
return kind: both `popKinds` calls yield `.ok []`, and `stackMatches` yields
`true`. This proves the primitive operand obligations; the instruction
traversal is separate.
:::

Lazy-cache initializers are called with no arguments. The captured entry and
`Nat.add` each take two, so neither can serve as an initializer. Write
$`C(p_+)` for the compiler's ordered initializer list
`cachedDeclarationNames natAddProgram`. The next results isolate whether
this list is empty.

:::theorem "nat-add-lowering-metadata" (parent := "compiler") (owner := "w6") (tags := "conditional") (uses := "nat-add-capture") (lean := "FirBlueprint.Targets.natAddLoweringMetadataOfLowerSupported") (autoDeps := false)
If `lowerSupported natAddProgram = .ok S`, then `S.closureDispatch`,
`S.closureDescriptors`, `S.globals` and `S.dataSegments` are empty, and
`S.memory = none`. Its initializer table is exactly
`S.initializers = cachedDeclarationNames natAddProgram`; this equation
retains the production cache calculation.
:::
:::proof "nat-add-lowering-metadata" (uses := "nat-add-generated-module")
Use the generated function and its absence of runtime operations in actual
module construction. The remaining fields are its production defaults and
the unchanged cache-name table.
:::

:::theorem "nat-add-validation-cache-boundary" (parent := "compiler") (owner := "w6") (tags := "conditional") (uses := "nat-add-capture, symbolic-module-validation, compiler-cache-name-table") (lean := "FirBlueprint.Targets.natAddCachedDeclarationNames, FirBlueprint.Targets.natAddCallSignatureNonemptyOfLowerSupported, FirBlueprint.Targets.natAddLazyCacheValidIffInitializersEmpty, FirBlueprint.Targets.natAddLazyCacheValidIffCachedDeclarationsEmpty, FirBlueprint.Targets.natAddLazyCacheValidIffCollectorEmpty") (autoDeps := false)
The source cache table is exactly
`cachedDeclarationNames natAddProgram = collectCachedCallsCode #[] (.let natAddCall (.return natAddCall.fvarId))`.
If `lowerSupported natAddProgram = .ok S`, the initializer predicate
`S.lazyCacheInitializersValid = true` holds exactly when the emitted table
`S.initializers` is empty. This is also equivalent to emptiness of the source
cache table, and hence of the displayed collector expression.
No collector-law, validator-success or canonical ABI premise is used.
:::
:::proof "nat-add-validation-cache-boundary" (uses := "nat-add-generated-module, nat-add-validation-local-rows, nat-add-lowering-metadata")
Both possible callees, the entry and `Nat.add`, take two arguments; unknown
names are rejected. A cache initializer must take none, so only the empty
table is valid. Lowering identifies the emitted table with the source cache
calculation. The captured declaration array reduces that calculation to
collection over the one real call/return body, without evaluating the collector.
:::

:::theorem "cache-collector-direct-call-equations" (parent := "frontier") (owner := "w6") (uses := "compiler-cache-name-table") (lean := "Fir.Wasm.collectCachedCallsCode_return, Fir.Wasm.collectCachedCallsCode_nonemptyFap") (autoDeps := false)
Prove two production collector equations for any name array `names`:
`collectCachedCallsCode names (.return x) = names`; and, whenever
`decl.value = .fap name args` and `args.isEmpty = false`,
`collectCachedCallsCode names (.let decl continuation) = collectCachedCallsCode names continuation`.
These laws preserve the existing accumulator on a nonempty direct call and
on return. They assert no validation result.
:::
:::proof "cache-collector-direct-call-equations"
The production return equation preserves the accumulator. The nonempty
call equation passes that accumulator unchanged to the continuation.
:::

:::theorem "nat-add-cache-names-of-collector-equations" (parent := "compiler") (owner := "w6") (tags := "conditional") (uses := "nat-add-capture, compiler-cache-name-table") (lean := "FirBlueprint.Targets.natAddCachedDeclarationNamesEmptyOfCollectorEquations") (autoDeps := false)
Assuming the two generic production laws in
{bpref "cache-collector-direct-call-equations"}[],
`cachedDeclarationNames natAddProgram = #[]`.
This calculation requires no lowering or validation premise.
:::
:::proof "nat-add-cache-names-of-collector-equations" (uses := "nat-add-capture-shape, nat-add-validation-cache-boundary")
Reduce collection over the actual two declarations, then apply the assumed
nonempty-call and return equations to the captured binary call.
:::

:::theorem "nat-add-cache-collector-empty" (parent := "frontier") (owner := "w6") (tags := "proof-interface") (uses := "nat-add-capture, compiler-cache-name-table") (lean := "FirBlueprint.Targets.natAddCacheEmpty") (autoDeps := false)
The captured program's production cache table is empty,
`cachedDeclarationNames natAddProgram = #[]`.
:::
:::proof "nat-add-cache-collector-empty" (uses := "cache-collector-direct-call-equations, nat-add-cache-names-of-collector-equations")
Start from the empty accumulator. The nonempty named call and the return
each preserve it. This calculation precedes validation of the symbolic module.
:::

:::theorem "nat-add-validation-module-shape" (parent := "compiler") (owner := "w6") (tags := "conditional") (uses := "nat-add-capture, symbolic-module-validation") (lean := "FirBlueprint.Targets.natAddModuleShapeOfLowerSupportedAndCacheEmpty") (autoDeps := false)
If `lowerSupported natAddProgram = .ok S` and
`cachedDeclarationNames natAddProgram = #[]`, then
`validateModuleShape S = .ok ()`. No canonical ABI or whole-validation
premise is used. The cache equation is the independent
{bpref "nat-add-cache-collector-empty"}[source calculation] above.
:::
:::proof "nat-add-validation-module-shape" (uses := "nat-add-generated-module, nat-add-lowering-metadata")
The actual singleton function/import/export rows have distinct identities.
The retained external import supplies consistent source types and signature;
empty runtime-operation metadata matches the real body. The other module
fields have their checked defaults, and the assumed cache equation closes
the initializer-arity loop.
:::

:::theorem "nat-add-validation-remaining-goals" (parent := "compiler") (owner := "w6") (tags := "conditional") (uses := "nat-add-capture, symbolic-module-validation") (lean := "FirBlueprint.Targets.natAddModuleValidationIffCacheEmptyAndFunction") (autoDeps := false)
If `lowerSupported natAddProgram = .ok S`, then `S` has exactly one generated
function `F`: `S.functions = #[F]`. Whole-module validation accepts `S` if
and only if $`C(p_+)=[]` and function validation accepts `F` in `S`.
Here acceptance means that the corresponding production checker,
`validateModule S` or `validateFunction S F`, returns `.ok ()`.
:::
:::proof "nat-add-validation-remaining-goals" (uses := "nat-add-generated-module, nat-add-validation-cache-boundary, nat-add-validation-module-shape")
Whole-module acceptance implies the public initializer predicate, hence
cache emptiness for this output. With that equation, the checked module shape
and initializer checks succeed, leaving precisely validation of the actual
singleton function. This also proves the converse.
:::

:::theorem "nat-add-validation-function-of-traversal" (parent := "compiler") (owner := "w6") (tags := "conditional") (uses := "nat-add-capture, symbolic-module-validation") (lean := "FirBlueprint.Targets.natAddValidatorLocalsUniqueOfLowerSupported, FirBlueprint.Targets.natAddValidateFunctionOfBodyTraversal") (autoDeps := false)
Assume successful lowering to `S` with `S.functions = #[F]`.
The production duplicate-local check returns `none`.
Two additional traversal equations suffice for `validateFunction S F = .ok ()`:
`collectLabels natAddSymbolicBody = []`, and
`checkInstructions (natAddValidatorContext S F) (some []) natAddSymbolicBody = .ok { fallthrough := none, branches := [] }`.
No canonical ABI premise is required. The two traversal equations remain
premises of the result.
:::
:::proof "nat-add-validation-function-of-traversal" (uses := "nat-add-capture-shape, nat-add-generated-module, nat-add-validation-local-rows")
The generated local identifiers are the two distinct parameters and fresh
result, independently of their kinds. Their actual duplicate check succeeds.
With no labels and the supplied terminal flow, the validator's label,
escaping-branch and fallthrough checks also succeed.
:::

::::theorem "symbolic-validator-straight-line-equations" (parent := "compiler") (owner := "w6") (tags := "proof-interface") (uses := "symbolic-module-validation") (lean := "Fir.Wasm.collectLabels_eq_flatMap, Fir.Wasm.checkInstructions_nil, Fir.Wasm.checkInstructions_cons, FirBlueprint.Targets.symbolicValidatorLocalGet, FirBlueprint.Targets.symbolicValidatorLocalSet, FirBlueprint.Targets.symbolicValidatorCall, FirBlueprint.Targets.symbolicValidatorReturn, FirBlueprint.Targets.symbolicValidatorLabelFreeInstructions") (autoDeps := false)
The production label collector and instruction checker satisfy the following
kernel equations on the fragment generated by `localGet`, `localSet`, `call`
and `ret`.
Fix any checker context `C`, optional operand stack `s?`, local identifier
`x`, call target `t` and instruction list `rest`. Write `Φ(s?)` only as an
abbreviation for the flow record `{ fallthrough := s?, branches := [] }`.
The required list equations are:

- `checkInstructions C s? [] = .ok Φ(s?)`.
- On `i :: rest`, first evaluate `checkInstruction C s? i` to a flow `a`,
  then `checkInstructions C a.fallthrough rest` to a flow `b`; the result is
  `.ok { fallthrough := b.fallthrough, branches := a.branches ++ b.branches }`.
  Either error is propagated unchanged.
- `collectLabels [] = []` and
  `collectLabels (i :: rest) = collectLabelsInstruction i ++ collectLabels rest`.
  For each of the four instruction forms in this fragment,
  `collectLabelsInstruction i = []`.

The single-instruction equations retain these exact branches:

:::table +header
*
  * Instruction
  * Production result
*
  * `localGet x`
  * If `C.localKind? x = some k`, return `.ok Φ(s?.map (fun s => s ++ [k]))`; otherwise return `.error (.unknownLocal C.function.name x)`.
*
  * `localSet x`
  * Require the same local lookup. For its kind `k`, evaluate `s?.mapM (fun s => popKinds C.function.name s [k])`; return `.ok Φ(r?)` on result `r?`, propagating an error unchanged. A missing local gives the same `unknownLocal` error.
*
  * `call t`
  * Require `C.callSignature? t = some σ`, or return `.error (.unknownCallTarget C.function.name)`. For each present stack `s`, pop `σ.params.toList` with `popKinds C.function.name`, then append `σ.results.toList`; propagate errors, or return the resulting optional stack in `.ok Φ(r?)`.
*
  * `ret`
  * For `s? = none`, return `.ok Φ(none)`. For `some s`, return `.ok Φ(none)` exactly when `stackMatches s C.function.results.toList = true`; otherwise return `.error (.stackMismatch C.function.name C.function.results.toList s)`.
:::

Local and call lookups remain required when `s? = none`. These are equations
for the existing production functions, including their failure branches,
not an alternative checker or a supplied validation-success assumption.
::::
:::proof "symbolic-validator-straight-line-equations"
Use the public instruction-list nil/cons equations. Label collection's
flat-map equation gives its nil/cons laws; all four instruction forms have
empty leaf-label collections. The `localGet`,
`localSet`, `call` and `ret` branch equations supply every success and
failure case in the table.
:::

:::theorem "nat-add-validated-body" (parent := "compiler") (owner := "w6") (tags := "conditional") (uses := "nat-add-capture, symbolic-module-validation") (lean := "FirBlueprint.Targets.natAddSymbolicBodyLabelFree, FirBlueprint.Targets.natAddSymbolicBodyCheckedOfLowerSupported") (autoDeps := false)
The actual six-instruction body has no labels:
`collectLabels natAddSymbolicBody = []`.
If `lowerSupported natAddProgram = .ok S`, canonical object ABI recognition
holds, and `S.functions = #[F]`, then
`checkInstructions (natAddValidatorContext S F) (some []) natAddSymbolicBody = .ok { fallthrough := none, branches := [] }`.
No label or instruction-traversal equation is supplied as a premise.
:::
:::proof "nat-add-validated-body" (uses := "nat-add-generated-instructions, nat-add-validation-stack-operands, symbolic-validator-straight-line-equations")
Apply the production label equations to the known body. For instruction
checking, use its actual indexed local and call lookups, the checked operand
pops and compatible return row, then compose the six branch equations with
the production instruction-list rules.
:::

:::theorem "nat-add-validated-function" (parent := "compiler") (owner := "w6") (tags := "conditional") (uses := "nat-add-capture, symbolic-module-validation") (lean := "FirBlueprint.Targets.natAddValidateFunctionOfCanonicalAbi") (autoDeps := false)
If `lowerSupported natAddProgram = .ok S`, canonical object ABI recognition
holds, and `S.functions = #[F]`, then `validateFunction S F = .ok ()`.
The actual generated function validates without a separate traversal premise.
:::
:::proof "nat-add-validated-function" (uses := "nat-add-validated-body, nat-add-validation-function-of-traversal")
Supply the checked empty-label and terminal-flow equations to the existing
function-validation theorem, which already discharges local uniqueness and
the surrounding checks.
:::

:::theorem "nat-add-validation-iff-cache-empty" (parent := "compiler") (owner := "w6") (tags := "conditional") (uses := "nat-add-capture, symbolic-module-validation") (lean := "FirBlueprint.Targets.natAddValidateModuleIffCacheEmptyOfCanonicalAbi") (autoDeps := false)
Assume `lowerSupported natAddProgram = .ok S` and canonical object ABI
recognition. Whole-module validation accepts `S` if and only if $`C(p_+)=[]`.
Canonical recognition and the source cache calculation remain explicit
inputs to proving unconditional validation of this capture.
:::
:::proof "nat-add-validation-iff-cache-empty" (uses := "nat-add-validation-remaining-goals, nat-add-validated-function")
The remaining-goals equivalence selects the actual generated function.
Its checked validation discharges the function conjunct, leaving precisely
emptiness of the source cache table.
:::

:::theorem "nat-add-symbolic-validation" (parent := "frontier") (owner := "w6") (uses := "nat-add-capture, symbolic-module-validation") (lean := "FirBlueprint.Targets.NatAddRun.validation") (autoDeps := false)
For every symbolic module $`S` returned by
{name Fir.Wasm.lowerSupported}`lowerSupported` on $`p_+`,
{name Fir.Wasm.validateModule}`validateModule` accepts it:
`lowerSupported p₊ = .ok S → validateModule S = .ok ()`.
This validates the same production output whose
existence is supplied by supported lowering, before adaptation and resolution.
:::
:::proof "nat-add-symbolic-validation" (uses := "nat-add-validation-iff-cache-empty, nat-add-cache-collector-empty, nat-add-canonical-type-recognition") (uses_intent := "technical")
Establish canonical ABI recognition and the independent source cache
calculation, then apply the checked validation equivalence. Production body
and function checking are already discharged under those inputs.
:::

:::theorem "nat-add-compiled-package" (parent := "compiler") (owner := "w6") (priority := "high") (uses := "nat-add-capture, wasm-support-check, symbolic-module-validation, supported-export-package") (lean := "FirBlueprint.Targets.NatAddRun.body, FirBlueprint.Targets.NatAddRun.packageExists") (autoDeps := false)
For the actual capture $`p_+`, production support holds. There is a
successful lowering whose output validates, adapts and resolves. The
generated internal row and supported export select the same function.
The source declaration is the captured entry, its effective result is
`tobject` and the context cache table is empty. The package is fixed
before invocation arguments are chosen.
:::
:::proof "nat-add-compiled-package" (uses := "nat-add-capture-shape, nat-add-supported-lowering, nat-add-symbolic-validation, nat-add-canonical-type-recognition, nat-add-cache-collector-empty, nat-add-adapted-call, nat-add-effective-result")
Apply validation, adaptation and resolution to one lowered module.
Use support and lowering to derive closure-flow safety. Construct an
export for the entry and recover the generated row from its context.
Use the row's canonical export to align the selected functions. Its
effective result equation identifies the ABI.
:::

The module imports `Nat.add` and exports `FirBlueprint.Targets.sourceNatAdd`
at index 1 with physical signature `(i32, i32) → i32`. The
{bpref "nat-add-parameter-classification"}[semantic parameter rows]
explain why both i32 inputs are object words.

### What happens at the imported call?

The generated addition function reads two arguments and calls an import. Its
caller can observe both the returned word and the arguments recorded in the
trace. Swapping the two arguments would still give the same sum, but it would
change that trace whenever the arguments differ.

:::definition "natural-import-handler-at" (parent := "contracts") (owner := "w6") (uses := "semantic-natural-response") (lean := "FirBlueprint.Contracts.NaturalImport.HandlerAt") (autoDeps := false)
Fix a concrete request, its initial runtime and the natural $`n` returned by
the source primitive. If allocating $`n` in the current heap produces a heap
and a word, the installed provider must return that heap and word with the
current world. This law can be stated and proved before choosing a caller.
:::

:::theorem "natural-import-budgeted-step" (parent := "execution") (owner := "w6") (tags := "conditional") (uses := "natural-import-handler-at, concrete-runtime-relation, semantic-natural-response") (lean := "FirBlueprint.Contracts.NaturalImport.externalStep_of_budget") (autoDeps := false)
Suppose the physical arguments decode to a request related to the source
request, and the source primitive returns its canonical natural response.
If the installed provider satisfies the local law and the current heap has
space for the result, the actual import returns a word representing that
natural. The new runtimes are related, with one corresponding event appended
to each trace. The failure channel is clear and the remaining allocation
budget is the initial budget less the cost of the result.
:::
:::proof "natural-import-budgeted-step" (uses := "natural-import-handler-at, concrete-runtime-relation")
Use the budget to construct the allocation and apply the provider law at that
allocation. The production response relation supplies the new heap witness.
Executing the external call then appends the event to each trace.
:::

The 32-bit memory round trip uses arithmetic reassembly of four
bytes. On the current toolchain, `#print axioms` reports only
`propext`, `Classical.choice` and `Quot.sound` for
`LinearMemory.readUInt32_of_writeUInt32_eq_ok`, this import step
and {bpref "nat-add-compiler-preservation"}[compiler preservation for addition].

:::definition "natural-operand-decoder" (parent := "contracts") (uses := "abi-kinds-and-carriers, concrete-runtime-relation") (lean := "FirBlueprint.Targets.decodeNaturalOperand, FirBlueprint.Targets.decodeNaturalLane") (autoDeps := false)
The provider decodes a word as an immediate, a persistent promoted
tag or a heap natural. For a heap reference it checks the live
header before reading the payload.
:::

:::theorem "natural-operand-decoding" (parent := "execution") (uses := "natural-operand-decoder, nat-add-input-domain, concrete-runtime-relation") (lean := "FirBlueprint.Targets.decodeNaturalOperand_tagged, FirBlueprint.Targets.decodeNaturalOperand_natural, FirBlueprint.Targets.decodeNaturalLane_refines") (autoDeps := false)
The checked decoder recovers each represented natural. For a
tagged value it returns the payload. For a canonical natural
allocation it recovers the mathematical value from the limbs.
:::

:::theorem "binary-natural-provider" (parent := "execution") (owner := "w6") (uses := "natural-import-handler-at, nat-add-input-domain, concrete-runtime-relation") (lean := "FirBlueprint.Targets.binaryNaturalProvider_handlerAt") (autoDeps := false)
Let $`f : \mathbb N \to \mathbb N \to \mathbb N` be a binary operation. Suppose two related words
represent naturals $`a` and $`b` in the current heaps. A provider configured
with the request's name and the two-argument object ABI reads those words and
satisfies the local handler law for $`f(a,b)`. Its decoder accepts immediate
words, promoted tags and multi-limb natural objects.
:::

:::proof "binary-natural-provider" (uses := "natural-operand-decoding")
Decode both operands before applying the binary operation and
allocating its result under the handler law.
:::

:::theorem "nat-runtime-implementation" (parent := "execution") (owner := "w6") (uses := "natural-import-handler-at, nat-add-contract, concrete-runtime-relation") (lean := "FirBlueprint.Targets.natAddProvider_handlerAt, FirBlueprint.Targets.natAddProvider_handlerAt_of_call") (autoDeps := false)
Choose `natAddProvider` for the target store. On related requests at the
two-argument object ABI, the provider satisfies the local handler law for
$`a+b` whenever the source operands represent $`a` and $`b`. A successful
source `Nat.add` call also recovers this operand domain and its canonical
response. The theorem concerns this host implementation. Linking a resident
Wasm addition routine would identify and verify a different implementation.
:::
:::proof "nat-runtime-implementation" (uses := "binary-natural-provider, nat-add-success-domain")
Specialize the binary provider to addition. The concrete decoder reads each
operand from its word and the current heap. The source handler's success
characterization recovers both naturals when starting from an observed call.
:::

:::theorem "binary-import-return" (parent := "execution") (owner := "w6") (tags := "conditional") (lean := "FirBlueprint.Contracts.BinaryImportReturn.body_wp, FirBlueprint.Contracts.BinaryImportReturn.export_terminatesWith") (autoDeps := false)
A caller reads its left and right parameters, calls a binary import, saves
the result in a local and returns it. If the installed import maps $`[x,y]`
and store $`s` to one value $`z` and store $`s'`, the caller returns $`z` in
that same store and preserves the rest of its caller's operand stack. This
works for any host function, including one that distinguishes its arguments.
:::
:::proof "binary-import-return"
The two local reads leave $`[y,x]` on the operand stack. The Wasm call
delivers $`[x,y]` to the host. Storing and reloading the result leaves the
store unchanged until the return.
:::

:::theorem "nat-add-adapted-call" (parent := "compiler") (owner := "w6") (tags := "conditional") (uses := "nat-add-capture") (lean := "FirBlueprint.Targets.natAddAdaptationOfCanonicalAbiAndCacheEmpty, FirBlueprint.Targets.natAddAdaptedModuleShape, FirBlueprint.Targets.natAddResolvedHostsOfCanonicalAbiAndCacheEmpty") (autoDeps := false)
Assume successful lowering, canonical object ABI recognition and an empty
source cache table. Adaptation and host resolution succeed on that generated
module. Its named export at index 1 reads locals 0 and 1, calls the `Nat.add`
import at index 0, saves the result in local 2 and returns it. Both operands
and the result are Wasm `i32` words.
:::
:::proof "nat-add-adapted-call" (uses := "nat-add-generated-module, nat-add-validation-iff-cache-empty")
Resolve the local identifiers and the callee in the generated rows. The last
instruction already returns, so adaptation adds no further instruction.
Resolving the sole import selects the external-call wrapper for its name and
signature.
:::

:::theorem "nat-add-primitive-return" (parent := "execution") (uses := "nat-add-capture-result, nat-add-input-domain, natural-import-handler-at, concrete-runtime-relation, return-post") (lean := "FirBlueprint.Targets.natAddPrimitiveReturnOfRelatedInputs") (autoDeps := false)
On two represented naturals, a binary addition operation with object
parameters returns a physical result from the installed provider whenever
the sum charge fits. Its final runtime refines the source effects, with
that charge deducted from the available bytes.
:::
:::proof "nat-add-primitive-return" (uses := "nat-runtime-implementation, natural-import-budgeted-step, nat-add-realization")
Relate the ordered request and use validation to identify the response.
Decode the physical lanes and apply the provider law with the budget.
:::


:::theorem "nat-add-installed-call" (parent := "execution") (uses := "nat-add-capture, concrete-export-termination") (lean := "FirBlueprint.Targets.natAddResolvedHostOfCanonicalAbi, FirBlueprint.Targets.natAddTargetExportOfPrimitiveCall") (autoDeps := false)
Host resolution installs the expected addition function.
A concrete primitive return yields the named export return in
that very store with that same physical result.
:::
:::proof "nat-add-installed-call" (uses := "nat-add-adapted-call, binary-import-return")
Read the resolved host at index zero. Use the actual adapted
body and the binary call theorem with the two operands in stack order.
:::


:::theorem "nat-add-preservation-of-lowering" (parent := "execution") (owner := "w6") (tags := "conditional") (uses := "nat-add-capture, named-source-entry, concrete-export-termination, return-post") (lean := "FirBlueprint.Targets.natAddExportPreservationOfCanonicalAbiAndCacheEmpty") (autoDeps := false)
Suppose production lowering succeeds on the retained capture, the classifier
recognizes its canonical object ABI and the source cache table is empty.
Then adaptation and resolution select one target module and one host
environment for every invocation below.

Take any related initial runtimes. Supply two represented naturals $`a,b`,
install the concrete addition provider, and reserve at least
`naturalAllocationBytes (a + b)` bytes in the current heap. Whenever the named
source entry returns $`v` with final runtime $`r_f`, the generated export
returns a word representing $`v`. Its final store satisfies the return
postcondition for $`r_f`, including the heap, globals, world, ordered trace
and clear failure channel.
:::
:::proof "nat-add-preservation-of-lowering" (uses := "nat-add-installed-call, nat-add-primitive-return, nat-add-capture-totality")
Source determinism identifies the result and final runtime of the given
execution. Resolve the addition import in the emitted module. The represented
operands and available bytes give a concrete primitive return with the
related effects. The binary caller then returns that word in the same store.
:::

:::theorem "nat-add-immediate-entry" (parent := "execution") (owner := "w6") (uses := "nat-add-input-domain, concrete-runtime-relation") (lean := "FirBlueprint.Targets.natAddImmediateEntry") (autoDeps := false)
Take an empty source runtime and initialize the target store for the module
with the selected provider. Every pair of naturals with $`a+b \le 2^{31}-1`
gives two related immediate words and a zero-byte result budget. This
constructs an entire class of permitted invocations. The preservation proof
also applies to represented heap operands and to sums that require allocation.
:::

:::theorem "nat-add-compiler-preservation" (parent := "execution") (owner := "w6") (priority := "high") (uses := "nat-add-capture, named-source-entry, executable_evaluation, concrete-export-termination, return-post") (tags := "program-instance, retire-after-return") (lean := "FirBlueprint.Targets.natAddCompilerPreservation") (autoDeps := false)
For the captured $`p_+` and its named entry $`e_+`, production lowering,
adaptation and host resolution succeed once, fixing the module $`M_+`,
export $`\hat e_+` and object ABI. For every invocation in the represented-input and current-heap
domain, under the independently specified primitive-implementation and resource
contracts, suppose the named source invocation returns a value $`v` and final
runtime $`r_f` after finitely many steps. Then the actual Wasm export returns a
value representing $`v` at $`A_+`, with its final store related to the full
source runtime $`r_f` under the return postcondition. This includes the world,
ordered trace, globals and heap relation, with a clear target failure channel.

The {bpref "compiler-invocation-domain"}[invocation conditions] here are the
installed addition provider, related starting states, two represented naturals,
and address space for their result.
The {bpref "nat-add-immediate-entry"}[immediate-input class] gives a concrete
family of such invocations.
:::
:::proof "nat-add-compiler-preservation" (uses := "nat-add-preservation-of-lowering, nat-add-supported-lowering, nat-add-canonical-type-recognition, nat-add-cache-collector-empty")
Apply the conditional theorem to the proved lowering result, canonical
object classifier equation and empty cache table. These facts fix the module
and host environment before any invocation is chosen.
:::

### What exactly can the compiled addition run?

:::theorem "nat-add-named-iff" (parent := "execution") (uses := "nat-add-capture-result, named-source-entry, source-fuel-runner, nat-add-input-domain") (lean := "FirBlueprint.Targets.NatAddRun.recovered, FirBlueprint.Targets.NatAddRun.named_iff") (autoDeps := false)
For any two source values a successful named return determines
two decoded naturals and the canonical observation. The run produces
that return exactly when the operands decode and fuel is at least six.
:::
:::proof "nat-add-named-iff" (uses := "nat-add-capture-entry-staging, nat-add-success-domain, nat-add-capture-totality, source-run-fuel-threshold, source-run-completeness")
A failing external request cannot yield a returned observation.
Invert the successful handler response to recover both inputs.
Use the five machine transitions and terminal inspection for the
exact fuel threshold.
:::


:::definition "nat-add-outcomes" (parent := "contracts") (uses := "return-post, nat-add-capture-result, natural-operand-decoder, binary-natural-provider") (lean := "FirBlueprint.Targets.NatAddRun.request, FirBlueprint.Targets.NatAddRun.failedRequest, FirBlueprint.Targets.NatAddRun.exhaustedPost, FirBlueprint.Targets.NatAddRun.sumPost, FirBlueprint.Targets.NatAddRun.decoded") (autoDeps := false)
Record the concrete request in declaration order. A successful call
retains the provider and advances the cursor by the result charge.
The physical decoder reads a singleton word from the final store.
On exhaustion the concrete failure records the requested end
and the entire initial runtime is preserved. The underlying allocator
also checks the limb count before allocating a large result.
:::


:::theorem "nat-add-space" (parent := "execution") (uses := "nat-add-input-domain, nat-add-outcomes, concrete-runtime-relation, physical-value-relation") (lean := "FirBlueprint.Targets.NatAddRun.cursor, FirBlueprint.Targets.NatAddRun.exhausted, FirBlueprint.Targets.NatAddRun.operandWidth, FirBlueprint.Targets.NatAddRun.sumWidth, FirBlueprint.Targets.NatAddRun.overflow") (autoDeps := false)
The result price is the exact cursor increase. A represented operand
has at most 536870907 limbs. A sum needs at most one more limb than
the longer operand, so an unpaid sum reports address exhaustion,
even though the allocator checks metadata width first.
:::
:::proof "nat-add-space" (uses := "natural-operand-decoding")
Use the natural object's 32-bit allocation extent and the canonical
base-$`2^{64}` expansion. Bound the sum by the next power of the
base. Invert allocation separately for immediate words, promoted
tags and ordinary limb arrays.
:::


:::theorem "nat-add-host-outcome" (parent := "execution") (uses := "nat-add-outcomes, nat-add-input-domain, concrete-export-trap, concrete-runtime-relation") (lean := "FirBlueprint.Targets.NatAddRun.primitive, FirBlueprint.Targets.NatAddRun.paidStep, FirBlueprint.Targets.NatAddRun.trapExport") (autoDeps := false)
For represented operands the installed addition primitive follows
the allocator result exactly. The paid call produces the refined
postcondition. A primitive trap propagates through the generated
export with its precise structured failure and unchanged runtime.
:::
:::proof "nat-add-host-outcome" (uses := "natural-operand-decoding, nat-add-space, nat-add-primitive-return, nat-add-adapted-call")
Decode both physical lanes and execute the provider. Identify the
paid result by determinism and the cursor equation. For a trap, read
both locals and apply the installed host call before the result write.
:::


:::theorem "nat-add-run-boundary" (parent := "execution") (uses := "nat-add-outcomes, concrete-export-termination, concrete-export-trap, named-source-entry, source-fuel-runner") (lean := "FirBlueprint.Targets.NatAddRun.boundary, FirBlueprint.Targets.NatAddRun.raw") (autoDeps := false)
For represented natural operands, the installed provider and a valid
starting cursor, the sum price fits exactly when the export succeeds.
Otherwise it traps at the requested end. Given a successful named
source run on two represented objects, recover the operands and this
criterion for existence of any successful target fuel. Every such
success satisfies the same exact postcondition.
:::
:::proof "nat-add-run-boundary" (uses := "nat-add-named-iff, nat-add-host-outcome, nat-add-space, nat-add-canonical-type-recognition, nat-add-installed-call, export-outcomes-disjoint")
Lift the primitive result or failure to the export. Recover the
input domain from the source run and compare any observed target
success with the specified outcome at a common larger fuel.
:::


:::theorem "nat-add-preparation" (parent := "execution") (uses := "nat-add-input-domain, concrete-runtime-relation, nat-add-outcomes") (lean := "FirBlueprint.Targets.NatAddRun.prepare, FirBlueprint.Targets.NatAddRun.readSum") (autoDeps := false)
Starting with the module's initial store, allocate any two mathematical
naturals whose combined input cost fits. The resulting operands are
related under one witness. A successful addition postcondition decodes
the returned word as their sum.
:::
:::proof "nat-add-preparation" (uses := "nat-add-space, nat-add-capture-totality, natural-operand-decoding, nat-add-literal-domain")
Extend the witness twice and preserve the first input across the
second literal using heap freshness. The final source value denotes
the sum, so its physical representative decodes in the final heap.
:::



:::theorem "nat-add-export-instance" (parent := "execution") (uses := "nat-add-capture-result, nat-add-input-domain, source-fuel-runner, nat-add-outcomes, supported-export-package, concrete-export-termination") (tags := "program-instance, retire-after-return") (lean := "FirBlueprint.Targets.NatAddRun.add, FirBlueprint.Targets.NatAddRun.exportInstance") (autoDeps := false)
Fix one compiled package. For any represented naturals with the
provider installed and room for the result, the named source run
returns at fuel six and the generated export terminates with the
related runtime and a result decoding to the sum. Starting from the
initial store, both inputs can be prepared whenever the two input
prices and the result price fit after the reserved prefix.
:::
:::proof "nat-add-export-instance" (uses := "nat-add-compiled-package, nat-add-run-boundary, nat-add-preparation, nat-add-capture-totality, source-run-fuel-threshold")
Specialize the paid branch to the fixed export, then decode its
returned word. For mathematical inputs, subtract the exact cursor
cost of preparation to establish the remaining result budget.
:::


### Executable addition from mathematical inputs

:::definition "nat-add-runner" (parent := "contracts") (uses := "nat-add-capture, nat-add-outcomes, natural-operand-decoder") (lean := "FirBlueprint.Targets.NatAddRun.read?, FirBlueprint.Targets.NatAddRun.run?, FirBlueprint.Targets.NatAddRun.required") (autoDeps := false)
Allocate both inputs from the initial store with the addition provider.
Invoke the selected export in stack order and decode its actual single
result. The required end is 1024 plus the three allocation prices for
the two inputs and their sum. The runner returns no number on failure.
:::


:::theorem "nat-add-runner-correct" (parent := "execution") (uses := "nat-add-runner, nat-add-outcomes") (tags := "program-instance, retain-control") (lean := "FirBlueprint.Targets.NatAddRun.read_eq, FirBlueprint.Targets.NatAddRun.complete, FirBlueprint.Targets.NatAddRun.sound") (autoDeps := false)
If the required end fits, all sufficiently large fuels yield the
mathematical sum. Conversely, a numeric answer at any fuel implies
that all three allocations fit and that the answer is the sum.
:::
:::proof "nat-add-runner-correct" (uses := "nat-add-export-instance, nat-add-preparation, nat-add-run-boundary, nat-add-space, natural-operand-decoding")
Invert both allocator responses. The raw export success identifies
the result postcondition. Uniqueness of operand decoding identifies
the recovered values with the original mathematical inputs.
:::


:::theorem "nat-add-executable" (parent := "execution") (uses := "nat-add-runner, symbolic-module-validation") (tags := "program-instance, retain-control") (lean := "FirBlueprint.Targets.NatAddRun.kernel, FirBlueprint.Targets.NatAddRun.fuelEq, FirBlueprint.Targets.NatAddRun.executable, FirBlueprint.Targets.NatAddRun.examples") (autoDeps := false)
One fixed generated package returns a number precisely for positive
Talos fuel and a required end at most $`2^{32}`. That number is the
sum. At fuel one the same package computes 20 plus 22, $`2^{31}-1`
plus one, and $`2^{64}-1` plus one. The last call needs 1112 bytes
including the reserved prefix.
:::
:::proof "nat-add-executable" (uses := "nat-add-compiled-package, nat-add-adapted-call, nat-add-installed-call, nat-add-runner-correct")
The six instructions share a nesting bound. Their sole call enters
a host import. All positive bounds give the same run and zero cannot
execute the body. Apply the eventual result at a positive bound and
use the canonical limb widths at the carry boundary.
:::



The execution uses a semantic host import. The
{bpref "nat-add-wasm-bytes"}[encoded binary question] remains separate.

## Compilation inputs and the first complete experiment
%%%
tag := "compilation-input-plan"
htmlSplit := .never
%%%

Generalizing compiler preservation needs a precise account of accepted programs
and the invariants their executions require. The first fixed-capture proof can
establish the needed facts directly from its actual code and inputs; it need
not wait for a new general checker. Three existing notions answer different
questions. {name Fir.LeanIR.CheckedImpureProgram}`CheckedImpureProgram` records
unique declaration names and impure hygiene. {bpref "wasm-support-check"}[Wasm
support] checks declaration hygiene, operation support, closure flow and reuse
capacity; it does not establish unique top-level declaration names.
Successful {name Fir.Wasm.lowerSupported}`lowerSupported` is an equation about
an actual compiler result. It runs declaration validation and lowering; the
production supported-export constructor still asks separately for closure-flow
safety, adaptation, host resolution and the selected declaration/result facts.
These notions must not be treated as interchangeable preconditions.

The compiler input has two judgments, with schematic names pending review:
$`\operatorname{SourceValid}(p,\Sigma,c)` and
$`\operatorname{BackendSupported}(p,\Sigma,T)`. Here $`p` is the final impure
LCNF program, $`\Sigma` records semantic signatures and constructor information,
$`c` is finite source evidence, and $`T` is the backend configuration and supported
operation profile. These are mathematical contracts, not new Lean declarations
or claims about what today's checker proves. They belong to the compiler
module. The runtime module fixes behavior and proves implementation laws;
the invocation module supplies represented data and resources.

:::table +header
*
  * Module and fact
  * Intended content
  * Excluded content
*
  * Compiler: {bpref "compilation-source-contract"}[source validity]
  * Unique declarations; lexical binding; semantic operation types and arities; explicit borrow/ownership rules. The first Nat subset below distinguishes borrowed parameters from produced results.
  * ABI carriers alone, handler correctness, compiler admission, or a certificate that future states are ready.
*
  * Compiler: {bpref "compilation-backend-domain"}[backend requirements]
  * Supported constructs, canonical representations and calling conventions, and declared primitive import signatures. The Nat profile describes these independently, and {bpref "nat-fragment-compiler-acceptance"}[fragment acceptance] derives the production guard.
  * Successful compilation, installed-handler laws, run capacity, or unreviewed count/encoding limits.
*
  * Compiler: actual package
  * Production lowering, symbolic validation, adaptation and resolution at common outputs, selecting the generated entry row, export and ABI.
  * Choosing some unrelated module or supplying a package as the conclusion of its own acceptance proof.
*
  * Runtime: {bpref "compiler-runtime-interface"}[fixed behavior $`\mathcal R`]
  * Request domains, response/effect and ownership clauses, and local resource demands for $`\Sigma`.
  * A chosen implementation, an unexplained successful call or the desired compiled execution.
*
  * Runtime: refinement and installation
  * Prove successful source-$`I` responses conform on the specified operation domain; independently prove the local $`I`/$`J` matching laws, then identify $`J` with the installed provider. Current domain membership comes from the source invariant; any required source availability is a separate law.
  * Merely resolving import names or assuming both sides satisfy the same nondeterministic relation.
*
  * Invocation: current representation
  * Semantically typed arguments, related current heaps/globals/world/traces, coherent ownership/cache facts and the actual generated entry layout.
  * Runtime-law proofs, resource sufficiency, future readiness or a supplied compiler invariant.
*
  * Invocation: resources
  * An explicit condition on input sizes, current allocation frontier/capacity and finite counters, with a proof yielding the needed execution-resource laws.
  * A bound defined by successful target execution or an assumption that every future target step is safe.
:::

Impure annotations alone may not carry the information needed by source
validity. A `tobject` can represent a natural, an array or another object; a
common physical carrier does not establish the semantic type required by a
particular operation. Prefer a small explicit typing/provenance judgment, with
finite evidence that an upstream producer can supply and a checker can verify.
The evidence must describe syntax and current-value types through concrete
rules. Its soundness theorem must establish initialization and preservation;
packaging those desired theorems as evidence fields would not solve the problem.
For a reusable checker route, keep the rules small rather than designing a
complete inference algorithm for erased LCNF. This route organizes later
generalization; it does not add a checker-soundness premise to the direct
{bpref "nat-add-compiler-preservation"}[captured Nat preservation proof].

### Ordered milestones and exit criteria

The {bpref "nat-add-executable"}[executable addition theorem] completes
the fixed experiment via a direct proof of the generated body.
The third step below generalizes admission to the canonical fragment.

1. *Construct the actual compiled package.* Use the existing
   {ref "nat-input-rules"}[check map] to prove
   {bpref "nat-add-compiled-package"}[the retained Nat capture's production
   equations]: classification/support, lowering, validation, adaptation,
   resolution and selected export at the same outputs. Exit: one fixed module,
   export, ABI and generated row, without a caller-supplied package certificate.
2. *Construct its represented entry.* Review the current input/heap domain and
   derive the needed source binding, target parameters, local alignment,
   ownership and runtime relation. Distinguish small/large and aliased Nat
   inputs from dead references, malformed layouts, wrong semantic families and
   bad arity. Exit: explicit input conditions and a proved entry construction;
   source decoding alone is not concrete heap validity.
3. *Derive the call-site evidence.* The
   {bpref "nat-fragment-admission"}[canonical fragment theorem] covers
   the actual addition and all reached literal and return sites.
   The {bpref "nat-add-site"}[general criterion] uses the returning
   source suffix and recovers the exact static test at any validated
   nonempty external addition.
4. *Prove compiler preservation for this capture.* Follow any supplied
   successful source execution and derive the actual selected export return
   with its ABI and full final-runtime relation. Exit:
   {bpref "nat-add-compiler-preservation"}[fixed-capture preservation], without
   free admission, invariant-preservation or future-target-path hypotheses.
   Review its compiled trust evidence and exhibit a permitted invocation.
5. *Compose the available application result when useful.* The checked
   {bpref "nat-add-capture-totality"}[source sum theorem] supplies successful
   execution and arithmetic meaning. Combine it with preservation to obtain
   the checked {bpref "nat-add-export-instance"}[all-input encoded-sum corollary]
   on the same representation/resource domain. This composition is not a
   prerequisite for preservation.
6. *Generalize only the facts exercised.* Extract reusable source/backend
   judgments, checker soundness and invariant laws from the concrete proof,
   then extend them to another producer or control-flow case and stored
   compression. The proposed Nat rules retain their independent mathematical
   specification; their finite body checker and operational soundness are
   separate results. General source preservation remains open.
   The older literal-prefix result is a reusable ingredient, not this capture's
   body.

Compilation *success* from a general admissible input is a separate acceptance
theorem; semantic preservation conditional on an actual successful compilation
is another. The first captured proof establishes its own actual package and
preservation, without pretending that today's support check ensures every
later pipeline stage succeeds. General checker work may subsequently replace
direct calculations while preserving the captured theorem's domain.

A sharper Nat input domain may be narrower than the current
{bpref "successful-export-property"}[successful-export property's] entry frame.
Compare them explicitly. If the new example theorem quantifies only over typed
Nat entries, give that scope its own statement; do not report it as a proof of
the broader existing property. Any general contract revision needs a reviewed
old/new domain comparison, including an explanation of rejected inputs.

This account records the exposition, graph and example acceptance criteria.
Shared source judgments, checker changes and production theorem interfaces
follow their existing owners' review. Live proof and authoring work follows
current user instructions and lane coordination rather than a historical
session's scope.

## Check map and first Nat-fragment rules
%%%
tag := "nat-input-rules"
htmlSplit := .never
%%%

This section supplies the reusable check map and a concrete mathematical
specification for a deliberately small fragment. The finite source-program
predicate and body membership checker describe actual impure syntax.
Operational soundness, production guard coverage and pipeline acceptance are
separate obligations from this static membership problem and from the direct
fixed-capture compiler experiment.

### What each existing check buys us

:::table +header
*
  * Check or equation
  * Established consequence and source
  * What is still separate
*
  * A `CheckedImpureProgram` containing $`p`
  * {name Fir.LeanIR.WellFormedAt.impure}`WellFormedAt.impure` carries unique declaration names and impure hygiene. Hygiene checks binder uniqueness and lexical/type-expression scope.
  * Semantic Nat typing, backend operation support, and compilation success.
*
  * `validateSupported p = .ok ()`
  * {name FirTalos.Concrete.validateSupported_facts}`validateSupported_facts` yields supported declarations and reuse-capacity safety. Declaration support includes hygiene, parameter classification and body-operation checks.
  * Closure-flow safety and top-level name uniqueness are not conclusions of this theorem.
*
  * `WasmSupported p`
  * Definitionally, supported declarations, closure-flow safety and reuse-capacity safety. {name Fir.Wasm.WasmSupported.impureHygienic}`WasmSupported.impureHygienic` derives hygiene.
  * This Boolean domain is not a proof of semantic operand types, target execution or success of every later pipeline stage.
*
  * `lowerSupported p = .ok M`
  * {name FirTalos.Concrete.validateSupported_of_lowerSupported}`validateSupported_of_lowerSupported` recovers source validation; the lowering equation also identifies the actual generated module.
  * {name FirTalos.Concrete.wasmSupported_iff_closureFlowSafe_of_lowerSupported}`wasmSupported_iff_closureFlowSafe_of_lowerSupported` leaves exactly closure-flow safety to obtain `WasmSupported`. No dynamic admission follows.
*
  * `adapt M = .ok T`
  * {name FirTalos.Correctness.adapt_source_valid}`adapt_source_valid` and {name FirTalos.Correctness.adapt_target_valid}`adapt_target_valid` recover FIR symbolic validation and Talos validation of the produced module.
  * Semantic preservation is not the conclusion of either validation equation.
*
  * Successful lowering and adaptation
  * {name FirTalos.Concrete.namesUnique_of_supportedPipeline}`namesUnique_of_supportedPipeline` derives unique source declaration names from the actual pipeline.
  * This is a consequence at the output boundary, not evidence that source validation alone checked uniqueness.
*
  * `resolveHosts M = .ok H`
  * The resolver validates the symbolic module and resolves its imports. {name FirTalos.Concrete.resolveHosts_aligned_of_adapt}`resolveHosts_aligned_of_adapt` derives import-count agreement for the same adapted output.
  * Host-contract satisfaction, semantic refinement of the chosen primitive implementation, and resident linking have distinct meanings. Import resolution does not prove all three.
*
  * Supported-export assembly
  * {name FirTalos.Concrete.ConcreteSupportedExport.exists_ofSupportedPipeline}`exists_ofSupportedPipeline` combines closure flow, actual lowering/adaptation/resolution and selected declaration/body/result classification into the generated export package.
  * Source entry representation, current-step admission, resource laws and source execution remain outside this construction.
:::

The exact implication at the source-validation boundary is useful:
$$`\operatorname{validateSupported}(p)=\operatorname{ok}()
\quad\Longrightarrow\quad
\bigl(\operatorname{WasmSupported}(p)\iff
\operatorname{closureFlowSafeProgram}(p)=\operatorname{true}\bigr).`
It is already a theorem, not a proposed stronger contract. We have no theorem
here that all hygienic programs are supported, that all supported programs
compile successfully, or that backend acceptance implies Nat operand validity.

The check map also distinguishes missing proof equations from missing semantic
facts. The current identity experiment still exposes proof-interface gaps in
expression classification/free-variable collection, cache-name collection and
symbolic instruction/label validation. The corresponding open nodes remain
unchanged. A source-domain proposal must not bypass those production checks
with a shadow classifier or native proof assumption.

### A finite source judgment on actual impure syntax

The first whole-program fragment contains exactly two distinct named
declarations in either order: a selected two-parameter code entry $`e` and the
two-parameter external declaration `Nat.add`. Both semantic signatures are fixed as
$`(\mathbb N,\mathbb N)\to\mathbb N`. This is the API meaning we intend to
verify, not information inferred from a `tobject` annotation. Declaration lookup
must find this actual external declaration; no unresolved names, oversaturation
or nullary cache calls are allowed.

The entry body is a finite sequence of natural literal or Nat-addition lets,
ending in a variable return. Operands are existing variables, as required by
LCNF. There are no joins, branches, recursive/internal calls, closures,
mutation, reference-count instructions, reset/reuse, scalar conversions or
unreachable code. These exclusions define the first experiment, not a claim
that the backend cannot support those forms. If the actual compiler capture
contains one, extend and justify its rule explicitly or choose a different
capture; do not edit the captured body to fit this grammar.

The {bpref "nat-add-capture-shape"}[actual binary Nat-add capture] has precisely
the two declarations and one addition-let/return body described here. Both
entry parameters and both external parameters are compiler-inferred borrowed
parameters; there are no RC instructions to extend this grammar for. Matching
this syntax does not establish operational soundness of the source rules or any
production backend check.

Let $`P` be the two distinct borrowed parameter names and $`L` the locally
produced names, initially empty. Every name in $`P\cup L` is assigned semantic
type $`\mathbb N`. Every let introduces a name fresh in $`P\cup L`, so the
following rules use the same name-based binding
identity as the source environment. The notation abbreviates the actual
`LCNF.Code.let`, `LCNF.LetValue.lit`, `LCNF.LetValue.fap`, `LCNF.Arg.fvar` and
`LCNF.Code.return` constructors; it does not define a replacement interpreter.

The {bpref "nat-fragment-source-rules"}[finite source judgment] has three rules:
$$`\frac{x\in L}{P;L\vdash\mathsf{return}\ x:\mathbb N}
\qquad
\frac{n\in\mathbb N\quad z\notin P\cup L\quad
P;L\cup\{z\}\vdash c:\mathbb N}
{P;L\vdash\mathsf{let}\ z:=n;\ c:\mathbb N}`
$$`\frac{x,y\in P\cup L\quad z\notin P\cup L\quad
\Sigma(\mathsf{Nat.add})=(\mathbb N,\mathbb N)\to\mathbb N\quad
P;L\cup\{z\}\vdash c:\mathbb N}
{P;L\vdash\mathsf{let}\ z:=\mathsf{Nat.add}(x,y);\ c:\mathbb N}.`
The two operands may be the same variable: addition reads them without mutating
the input objects. Operand use is membership in $`P\cup L`; there is no
separate alias-let or closure-call rule in this first fragment.

These conservative rules read borrowed or local operands without consuming a
name, including repeated or aliased operands, and return a locally produced
result. A broader rule permitting return of any scoped name would require an
explicit ownership-transfer rule or RC support for borrowed inputs. That
extension is outside this first fragment; the checked static rules do not
establish their operational sufficiency.

The `SourceProgram` predicate fixes the two-declaration shape, distinct names,
parameter arities and distinct identities, extern/code forms and borrowed flags,
together with the body and return-ownership rules above. Production annotation
hygiene is a further obligation on these source rules and the independent
backend profile. Initialize
$`P` with the entry's two parameter names and $`L` with the empty set. For this small fragment,
the syntax and fixed signatures determine the derivation: an extra producer-
supplied certificate is unnecessary. For the conservative body rules,
{bpref "nat-fragment-body-check"}[`checkSourceCode_iff`] proves that the Boolean
body check accepts exactly `SourceCode`; its true case reconstructs the finite
derivation. This reflects body membership, separately from `SourceProgram`'s
declaration constraints and from operational soundness in the production source
semantics. Wider erased fragments may
need additional evidence; we do not require a general inference algorithm now.

For the actual capture, the clauses and evidence are:

:::table +header
*
  * Clause
  * Exact Nat case and evidence boundary
*
  * Declarations and binding
  * Exactly the code entry and distinct `Nat.add` external; two distinct entry parameters, one fresh result binder, one binary `.fap` and return. Both declarations are safe/nonrecursive with no level parameters. The {bpref "nat-add-capture-shape"}[shape theorem] checks these stored facts.
*
  * Semantic typing and arity
  * Both signatures are $`(\mathbb N,\mathbb N)\to\mathbb N`; each call has exactly two scoped Nat operands and its fresh result is assigned type Nat. The `SourceCode` rules express this typing independently of `tobject`; operational soundness remains open.
*
  * Borrow and ownership
  * Both parameter arrays are borrowed; addition reads operands nonconsumingly and may receive aliases. The actual return selects its locally produced result. No mutation, RC instruction, closure or reset/reuse occurs. The flags/body are checked; the conservative ownership-rule soundness remains proof work.
*
  * Backend
  * All parameter, result and let annotations are canonical `tobject`; the external retains source metadata `all: lean_nat_add`. Its production Wasm import is `lean.extern` / `Nat.add`, with key `.external Nat.add` and two `tobject` parameters and one `tobject` result. The {bpref "nat-add-capture-static-checks"}[closed static checks] cover closure flow, reuse and external retention. Classification, support, actual output and its validation remain tagged compiler obligations. Target function/import counts must come from that output, not a new input assumption.
*
  * Primitive behavior
  * {bpref "nat-add-input-domain"}[Two decoded Nat arguments] determine the {bpref "nat-add-contract"}[canonical sum response] and its heap/cursor/world effects; source resumption appends the event. Metadata is unrestricted by this response clause, so declaration/ABI alignment remains a compiler obligation. The validation handler's conformance and domain availability are separately checked.
*
  * Current invocation
  * The {bpref "nat-add-preservation-of-lowering"}[direct capture proof] takes two source naturals, their related concrete words and one witness relating the current source runtime to the target runtime. The compiled body supplies the order of parameters and the result local.
*
  * Installation and resources
  * Install {bpref "nat-runtime-implementation"}[the verified addition provider]. For a current heap with {name Fir.Wasm.Concrete.MemoryState.AddressSpaceBudget}`AddressSpaceBudget k`, the inequality `naturalAllocationBytes (a + b) ≤ k` suffices for the result allocation. Inputs are already represented at entry. The {bpref "nat-add-immediate-entry"}[immediate-input class] constructs such entries from the empty runtime.
:::

### Backend profile and invocation meaning are different predicates

The {bpref "nat-fragment-backend-profile"}[backend profile] requires
the canonical impure `tobject` type expressions on the entry and external
parameters/results and on every local binder in the fragment, with the
retained `all: lean_nat_add` external entry and binary calling convention.
That entry is source metadata: production import construction uses module
`lean.extern`, item `Nat.add` and key `.external Nat.add` with the declared
`tobject` signature.
Name uniqueness remains explicit on the source side. These clauses describe
the fragment independently of `WasmSupported p`. The two predicates accept
either declaration order and allow unused entry parameters.

:::theorem "nat-fragment-compiler-acceptance" (parent := "compiler") (owner := "w6") (uses := "nat-fragment-source-rules, nat-fragment-backend-profile, wasm-support-check, symbolic-module-validation") (lean := "FirBlueprint.Targets.NatFragment.natFragmentCompilerAcceptance") (autoDeps := false)
Let $`p` satisfy `SourceProgram p e` and `CanonicalTObjectProgram p`.
Then its declaration names are unique, it satisfies impure hygiene and
`WasmSupported p`, and its source cache table is empty. There are a symbolic
module $`M`, an adapted module $`T` and resolved hosts $`h` such that
`lowerSupported p = .ok M`, `validateModule M = .ok ()`,
`adapt M = .ok T` and `resolveHosts M = .ok h`.
:::

:::proof "nat-fragment-compiler-acceptance" (uses := "nat-fragment-support-split")
The source rule supplies the body and both declaration shapes. Its support
split covers closure flow and reuse safety. The canonical annotations and
body rules give the typed local rows, cache equation and straight-line
lowering. Symbolic validation checks those actual rows. Adaptation and
resolution then give the concrete export and resolved import bindings.
:::

The first profile uses `tobject` for natural literals at every size. Precise
`tagged` annotations need a separate checked source-range rule: a natural
literal at $`2^{63}` evaluates to a heap value and therefore cannot satisfy a
`tagged` result relation. Passing the current support and validation checks
does not repair that representation mismatch. This boundary concerns the
admitted input domain, before any target execution claim.

Typing a parameter as Nat does not construct its runtime value. For a runtime
$`s`, environment $`\eta` and mathematical valuation $`\rho:\Gamma\to\mathbb N`,
use {bpref "nat-fragment-entry-meaning"}[the proposed realization condition]
$$`\operatorname{Fresh}(s)\ \land\
\forall x\in\Gamma,\ \exists v,\quad
\operatorname{lookup}(\eta,x)=\operatorname{some}(v)\ \land\
\operatorname{NatArg}(s,v,\rho(x)).`
Here $`\operatorname{NatArg}` is the existing
{name FirBlueprint.Targets.NatArgument}`NatArgument` relation. Freshness means
that heap locations are distinct and every heap key is strictly below
$`s.\mathrm{nextLocation}`: this component is now formalized as
{bpref "source-heap-freshness"}[`SourceHeapFresh`]. The
{bpref "nat-fragment-values"}[affine calculation] uses the lookup
bound alone with a valuation specialized to the two inputs. The
stronger freshness and scope conditions above are present-state facts.
They ensure that allocating at the cursor cannot shadow an
existing operand. The new cell then has a different location from every old
cell, and advancing the cursor preserves freshness.

This is a source-domain condition only. `NatArgument` accepts every tagged
payload understood by the source decoder; it does not itself certify valid
physical tagging, reference-count capacity, target addresses or available
memory. For example, source decoding accepts a live ordinary natural cell with
reference count zero. Reading it in this borrowed, RC-free body does not
consume that count, but the cell need not satisfy the concrete heap relation.
This diagnostic separates decoder acceptance from valid public entry; it
does not enlarge the intended invocation domain to malformed heaps. Aliased
source operands likewise still require coherent concrete representation.
The invocation adapter must construct the concrete runtime relation,
ABI entry and resource facts separately, including any representation bounds.
For source entry, two values are bound to the two distinct parameter names.
The return theorem must quantify over an explicitly reviewed input domain;
no additional ownership or target-frame premise is silently added to the old
successful-export property.

### Return preservation for the fragment

:::theorem "nat-fragment-compiler-preservation" (parent := "execution") (owner := "w6") (uses := "nat-fragment-source-rules, nat-fragment-backend-profile, nat-fragment-prices, symbolic-module-validation, named-source-entry, executable_evaluation, concrete-runtime-relation, concrete-export-termination, return-post") (lean := "FirBlueprint.Targets.NatFragment.natFragmentCompilerPreservation") (autoDeps := false)
Given `SourceProgram p e` and `CanonicalTObjectProgram p`, production lowering,
symbolic validation, adaptation and host resolution succeed for one choice of
modules and hosts before any invocation is chosen.

Start with related source and target runtimes, two source naturals and their
related object words, and the concrete addition provider installed. The current
heap must have room for the body cost `namedAllocationBytes p e a b`, which
charges each literal and addition in order. If the named source invocation
under `validationExternals` returns $`v` in runtime $`r_f`, the generated
export returns a word representing $`v` at the object ABI. Its final store
satisfies the full return postcondition for $`r_f`, including the ordered trace.
The source argument list is left then right. The Talos operand-stack list is
right then left.
:::

:::proof "nat-fragment-compiler-preservation" (uses := "natural-import-budgeted-step, nat-runtime-implementation")
The proof uses the same static compiler construction as
{bpref "nat-fragment-compiler-acceptance"}[fragment acceptance]. Bind the two
source values to the generated entry slots. Induct over the source body rules,
preserving the representation of existing locals when each let binds its
result. Charge each literal or import from the remaining budget. Source
determinism identifies the resulting observation with the given successful
execution. The generated export runs the related body and returns the
represented value, heap, globals, world and trace.
:::

### Computing the answer and every allocation

For example, the {ref "nat-fragment-multistep-example"}[four-let program]
has answer $`2a+b+1`. Its result alone does not determine the cost.
Every let runs, including those whose result the program never reads.

:::definition "nat-fragment-prices" (parent := "contracts") (uses := "nat-fragment-source-rules, nat-add-input-domain") (lean := "FirBlueprint.Targets.NatFragment.bindNatural, FirBlueprint.Targets.NatFragment.inputNaturals, FirBlueprint.Targets.NatFragment.allocationBytes, FirBlueprint.Targets.NatFragment.namedAllocationBytes, FirBlueprint.Targets.NatFragment.PreservesNamedExecution") (autoDeps := false)
Assign meanings to both parameters by name. Each literal contributes
its own allocation price. Each addition contributes the price of the
sum of the two current meanings. Extend the valuation at the binder
and continue. The named preservation property requires this body
budget, related inputs and an installed addition provider.
:::



:::definition "nat-fragment-formula" (parent := "contracts") (uses := "nat-fragment-source-rules, nat-fragment-prices") (lean := "FirBlueprint.Targets.NatFragment.Form, FirBlueprint.Targets.NatFragment.Form.atPair, FirBlueprint.Targets.NatFragment.Form.plus, FirBlueprint.Targets.NatFragment.Formula, FirBlueprint.Targets.NatFragment.Formula.bytes, FirBlueprint.Targets.NatFragment.Formula.prepend, FirBlueprint.Targets.NatFragment.writeForm, FirBlueprint.Targets.NatFragment.inputForms, FirBlueprint.Targets.NatFragment.analyze, FirBlueprint.Targets.NatFragment.formula, FirBlueprint.Targets.NatFragment.specialize") (autoDeps := false)
An affine form is a triple of naturals denoting $`ia+jb+c`. Start
the parameters at $`a` and $`b`. A literal gives a constant and a
sum adds triples componentwise. Record every bound expression in
order and select the returned expression separately. Evaluate the
recorded forms at the input pair to compute the total body price.
The analysis assumes checked syntax. Its fallback for other programs
has no correctness claim.
:::



:::theorem "nat-fragment-cost-analysis" (parent := "execution") (uses := "nat-fragment-formula, nat-fragment-profile") (lean := "FirBlueprint.Targets.NatFragment.Form.sum, FirBlueprint.Targets.NatFragment.specialize_write, FirBlueprint.Targets.NatFragment.specialize_input, FirBlueprint.Targets.NatFragment.analyzeBytes, FirBlueprint.Targets.NatFragment.EntryProfile.formula_eq, FirBlueprint.Targets.NatFragment.EntryProfile.formula_bytes") (autoDeps := false)
For a checked profile, the sum of the prices of the analyzed
forms equals the named body budget on every input pair.
:::
:::proof "nat-fragment-cost-analysis" (uses := "nat-fragment-source-rules")
Evaluating the forms commutes with initializing the parameters,
binding a result and adding two values. Use the source rules to
follow all the binders in order, even after the last use of a value.
:::



:::definition "nat-fragment-values" (parent := "contracts") (uses := "nat-fragment-formula, nat-add-input-domain, source-runtime-model") (lean := "FirBlueprint.Targets.NatFragment.Below, FirBlueprint.Targets.NatFragment.Meanings") (autoDeps := false)
Every successful heap lookup has a location strictly below the
source allocation cursor. Every scoped identifier looks up to a
value denoting its assigned form at the chosen inputs. The lookup
condition suffices for this calculation even without a separate
uniqueness condition for heap keys.
:::



:::theorem "nat-fragment-write" (parent := "execution") (uses := "nat-fragment-values, nat-fragment-profile") (lean := "FirBlueprint.Targets.NatFragment.Below.after, FirBlueprint.Targets.NatFragment.Meanings.write, FirBlueprint.Targets.NatFragment.EntryProfile.meanings, FirBlueprint.Targets.NatFragment.literalNatArgument, FirBlueprint.Targets.NatFragment.NatArgument.afterLiteral, FirBlueprint.Targets.NatFragment.NatArgument.transportHeap") (autoDeps := false)
Two decoded natural arguments establish the value relation at
entry when old locations lie below the cursor. Literal allocation
preserves the old meanings and binds the new form to its value.
The same reasoning applies to a sum with the literal's heap and
next location.
:::
:::proof "nat-fragment-write" (uses := "nat-add-literal-domain")
Tags leave the heap alone. Fresh allocation inserts a new head
cell above every successful old lookup. Distinguish the newly bound
identifier from the earlier ones and use the exact resulting heap.
:::



:::definition "nat-fragment-computation" (parent := "contracts") (uses := "nat-fragment-values, nat-fragment-metered-sites, unified-program-meter, source-fuel-runner") (lean := "FirBlueprint.Targets.NatFragment.Computes, FirBlueprint.Targets.NatFragment.neededFuel, FirBlueprint.Targets.NatFragment.EvaluatesFormula") (autoDeps := false)
The source computation records the terminal path, final value
meaning and total measured charge. The named result fixes the
observation for both the ordinary interpreter and its metered
version. Required fuel includes entry and terminal inspection.
:::



:::theorem "nat-fragment-evaluation" (parent := "execution") (uses := "nat-fragment-computation, nat-fragment-profile") (lean := "FirBlueprint.Targets.NatFragment.Computes.prepend, FirBlueprint.Targets.NatFragment.EntryProfile.computesBody, FirBlueprint.Targets.NatFragment.EntryProfile.evaluatesFormula") (autoDeps := false)
Given two decoded inputs and the source cursor condition, the
program returns a value denoting its affine answer. Both interpreters
produce the specified observation exactly at or above the computed
fuel threshold. The meter charges the price of the analyzed forms.
:::
:::proof "nat-fragment-evaluation" (uses := "nat-fragment-write, nat-fragment-call-replay, nat-add-realization, source-run-fuel-threshold")
Induct over the source derivation using the evolving value relation.
For addition, use handler availability to build the returning path,
then recover the three transitions and identify the operands by
uniqueness of decoding. The let pays once. Entry, request handling,
resumption and return add no further bytes.
:::



:::theorem "nat-fragment-decoded-return" (parent := "execution") (uses := "nat-fragment-computation, nat-add-runner, concrete-export-termination, return-post") (lean := "FirBlueprint.Targets.NatFragment.decodedFormula, FirBlueprint.Targets.NatFragment.EntryProfile.exportFormula") (autoDeps := false)
Under the representation and provider conditions, a budget for the
analyzed forms suffices for both the source result and a related export
return. The physical result word decodes to the affine answer.
:::
:::proof "nat-fragment-decoded-return" (uses := "nat-fragment-evaluation, nat-fragment-cost-analysis, nat-fragment-compiler-preservation, natural-operand-decoding")
Derive the cursor condition from the concrete runtime relation. Feed
the source theorem into preservation. Transfer the natural meaning
using equality of observed heaps and decode the represented result.
:::



### Reading the failure boundary from the program

:::definition "nat-fragment-first-unpaid" (parent := "contracts") (uses := "nat-fragment-formula, nat-add-outcomes") (lean := "FirBlueprint.Targets.NatFragment.firstUnpaid, FirBlueprint.Targets.NatFragment.Formula.demands, FirBlueprint.Targets.NatFragment.unpaidPost") (autoDeps := false)
Inspect the computed naturals in binding order, charging each
representation at the current cursor. Stop at the first one whose
price exceeds the remaining address space. Record the pre-request
cursor and the natural. The trap postcondition requires the same
cursor and the allocator's structured failure, including the
separate limb-count overflow check.
:::



:::theorem "nat-fragment-exhaustion" (parent := "execution") (uses := "nat-fragment-first-unpaid, nat-fragment-profile, concrete-export-trap, concrete-runtime-relation") (lean := "FirBlueprint.Targets.NatFragment.firstUnpaid_none, FirBlueprint.Targets.NatFragment.Formula.fits, FirBlueprint.Targets.NatFragment.wpUnpaid, FirBlueprint.Targets.NatFragment.EntryProfile.traps") (autoDeps := false)
From a valid cursor the scan finishes without failure exactly
when the total body cost fits. For any represented input pair with
the provider installed, a failure prediction implies the actual
generated export traps at that cursor with the predicted error.
:::
:::proof "nat-fragment-exhaustion" (uses := "nat-fragment-compiler-acceptance, nat-add-space, nat-add-host-outcome")
Induct on the generated instruction sequence. Each paid import
advances the cursor by its exact price and preserves the related
local variables. At the first unpaid operation use the installed
literal or addition host to derive a trap before the local write.
Lift the body postcondition to the named export.
:::



:::theorem "nat-fragment-one-fuel" (parent := "execution") (uses := "nat-fragment-profile, concrete-export-termination") (lean := "FirBlueprint.Targets.NatFragment.EntryProfile.oneFuel") (autoDeps := false)
Every positive Talos fuel gives the same raw export execution
as fuel one. Fuel zero cannot yield success.
:::
:::proof "nat-fragment-one-fuel" (uses := "nat-fragment-compiler-acceptance")
Inspect the actual local accesses, calls and return. Every call is
an import. No instruction transfers to an internal tail call, and
the function body is nonempty. The fuel bounds recursive nesting.
:::



:::definition "nat-fragment-runner" (parent := "contracts") (uses := "nat-fragment-first-unpaid, nat-add-runner") (lean := "FirBlueprint.Targets.NatFragment.inputEnd, FirBlueprint.Targets.NatFragment.prepare?, FirBlueprint.Targets.NatFragment.execute?, FirBlueprint.Targets.NatFragment.answer?, FirBlueprint.Targets.NatFragment.Formula.required, FirBlueprint.Targets.NatFragment.OutcomeAt") (autoDeps := false)
Start with the module's initial store and allocate the two input
naturals. The raw runner retains the actual Wasm result and store.
The numeric projection decodes only a successful return. The required
end includes 1024 reserved bytes, both inputs and every body price.
The prediction distinguishes failed preparation, a trap in the body
and a decoded success.
:::



:::theorem "nat-fragment-inputs" (parent := "execution") (uses := "nat-fragment-runner, concrete-runtime-relation, nat-add-input-domain") (lean := "FirBlueprint.Targets.NatFragment.prepare_fits, FirBlueprint.Targets.NatFragment.preparedPair") (autoDeps := false)
Both input allocations succeed exactly when their end fits.
They produce a shared refinement witness, a valid cursor at the
computed end, two represented words and the installed provider.
:::
:::proof "nat-fragment-inputs" (uses := "nat-add-preparation, nat-add-space")
Use the two successful allocation equations in the forward
direction. For the converse use the checked preparation theorem
with this generated module.
:::



:::theorem "nat-fragment-executable" (parent := "execution") (uses := "nat-fragment-source-rules, nat-fragment-backend-profile, nat-fragment-runner, nat-fragment-computation, symbolic-module-validation") (lean := "FirBlueprint.Targets.NatFragment.EntryProfile.outcome, FirBlueprint.Targets.NatFragment.EntryProfile.zero, FirBlueprint.Targets.NatFragment.EntryProfile.answer_iff, FirBlueprint.Targets.NatFragment.natFragmentExecutable") (autoDeps := false)
One compilation works for every input pair. The runner returns
a number exactly for positive Talos fuel and a required end of at
most $`2^{32}`. That number is the affine answer. For positive fuel
the full result also distinguishes failure of input preparation
from the precise first unpaid body request. The source computation
and the budget equation hold separately.
:::
:::proof "nat-fragment-executable" (uses := "nat-fragment-cost-analysis, nat-fragment-evaluation, nat-fragment-decoded-return, nat-fragment-exhaustion, nat-fragment-one-fuel, nat-fragment-inputs")
Split first on preparation and then on the scan. Use the paid
export theorem or the trap theorem on the prepared store. Transport
the eventual result to any positive fuel by the nesting argument.
Exclude zero fuel by the nonempty body.
:::



:::theorem "nat-fragment-rectangle" (parent := "execution") (uses := "nat-fragment-runner, nat-fragment-prices") (lean := "FirBlueprint.Targets.NatFragment.width_bound, FirBlueprint.Targets.NatFragment.width_pos, FirBlueprint.Targets.NatFragment.width_mono, FirBlueprint.Targets.NatFragment.price_eq, FirBlueprint.Targets.NatFragment.price_mono, FirBlueprint.Targets.NatFragment.Form.monotone, FirBlueprint.Targets.NatFragment.Formula.monotone, FirBlueprint.Targets.NatFragment.EntryProfile.rectangle") (autoDeps := false)
A numeric answer at one pair guarantees an answer no larger than
it at every componentwise smaller pair, using fuel one. The cost
is also monotone. Above the immediate range a natural with $`w`
limbs costs $`32+8w` bytes, including the one-limb promoted case.
:::
:::proof "nat-fragment-rectangle" (uses := "nat-fragment-executable")
Characterize a positive width bound by the corresponding strict
power bound. This makes width and hence price monotone. All the
coefficients are nonnegative, so each price and the total required
end are monotone in each input.
:::



The theorem runs a Talos module with resolved imports. The
{bpref "nat-fragment-wasm-bytes"}[closed binary theorem] has a separate
domain and execution model.

### Which inputs does the code actually read?

Even if the final formula has zero coefficient for a parameter, an
earlier addition might have read it. Its value then matters to source
validation, the trace and the space budget. We therefore inspect
operands throughout the body.

:::definition "nat-fragment-reads" (parent := "contracts") (uses := "nat-fragment-profile, nat-add-input-domain, nat-fragment-values") (lean := "FirBlueprint.Targets.NatFragment.reads, FirBlueprint.Targets.NatFragment.Earlier, FirBlueprint.Targets.NatFragment.EntryProfile.Accepts, FirBlueprint.Targets.NatFragment.select, FirBlueprint.Targets.NatFragment.input?, FirBlueprint.Targets.NatFragment.decode?") (autoDeps := false)
List every operand and the return variable. A read parameter must
denote a natural, and `Earlier` requires any heap pointer in that
slot to precede the entry cursor. The executable decoder looks up
the entry, replacing each unread parameter by tagged zero before
decoding the pair.
:::


:::theorem "nat-fragment-necessary" (parent := "execution") (uses := "nat-fragment-reads, nat-fragment-returns, concrete-runtime-relation") (lean := "FirBlueprint.Targets.NatFragment.earlier_of_related, FirBlueprint.Targets.NatFragment.Earlier.after, FirBlueprint.Targets.NatFragment.Earlier.pull, FirBlueprint.Targets.NatFragment.pair_lookup, FirBlueprint.Targets.NatFragment.EntryProfile.needs, FirBlueprint.Targets.NatFragment.EntryProfile.decode_iff, FirBlueprint.Targets.NatFragment.EntryProfile.decode_some") (autoDeps := false)
If the borrowed pointers that are read precede the cursor, a source
return implies decoding succeeds. Decoding succeeds exactly when each
read parameter denotes a natural. Related object words automatically
give the pointer bound.
:::
:::proof "nat-fragment-necessary" (uses := "nat-fragment-call-replay")
Follow a borrowed name to its first read. Fresh lets cannot hide it.
Invert the successful validation call there to recover its natural.
Pull that fact back through every preceding allocation, which leaves
the older location unchanged. An unused slot always decodes as zero.
:::


:::definition "nat-fragment-agreement" (parent := "contracts") (uses := "nat-fragment-reads, nat-fragment-returns, unified-program-meter") (lean := "FirBlueprint.Targets.NatFragment.Agree, FirBlueprint.Targets.NatFragment.AgreesOn, FirBlueprint.Targets.NatFragment.SameReturn") (autoDeps := false)
Two environments agree on the names read by a body. For a suffix
it suffices to compare only names already in scope. For a returning
execution, transfer means preserving its observation at every fuel
where it returns, including its charge whenever measured.
:::


:::theorem "nat-fragment-source-independence" (parent := "execution") (uses := "nat-fragment-agreement, nat-fragment-computation") (lean := "FirBlueprint.Targets.NatFragment.Agree.bind, FirBlueprint.Targets.NatFragment.AgreesOn.bind, FirBlueprint.Targets.NatFragment.EntryProfile.sameOn, FirBlueprint.Targets.NatFragment.SameReturn.step, FirBlueprint.Targets.NatFragment.EntryProfile.sameBody, FirBlueprint.Targets.NatFragment.EntryProfile.sameEntry, FirBlueprint.Targets.NatFragment.EntryProfile.transfer") (autoDeps := false)
Changing unread arguments preserves each completed source return
and its measured cost. In particular a formula evaluation with
zero in those slots transfers back to the original arguments.
:::
:::proof "nat-fragment-source-independence" (uses := "nat-fragment-call-replay")
Bind identical results in both environments. For an addition the
lookups agree, so staging, the handler response, the restoration and
all three charges agree. Prepend these steps and use the argument
in both directions to transfer exact thresholds.
:::


:::theorem "nat-fragment-source-domain" (parent := "execution") (uses := "nat-fragment-reads, nat-fragment-computation") (lean := "FirBlueprint.Targets.NatFragment.EntryProfile.computeDecoded, FirBlueprint.Targets.NatFragment.EntryProfile.returns_iff") (autoDeps := false)
Suppose existing heap locations and any read argument pointers
precede the cursor. A named call returns a value precisely when its
fuel reaches `neededFuel` and `decode?` succeeds. The decoded pair
also gives the exact answer and charge.
:::
:::proof "nat-fragment-source-domain" (uses := "nat-fragment-necessary, nat-fragment-source-independence, nat-fragment-evaluation")
Run the code on the selected pair, then transfer the evaluation.
Conversely recover a decoded pair from any return and identify the
observations by determinism to recover the fuel inequality.
:::


:::definition "nat-fragment-slots" (parent := "contracts") (uses := "nat-fragment-reads, nat-fragment-profile") (lean := "FirBlueprint.Targets.NatFragment.Slots.Equivalent, FirBlueprint.Targets.NatFragment.Slots.Aligned, FirBlueprint.Targets.NatFragment.Slots.Independent") (autoDeps := false)
Compare local frames with the same stack, layout size and values
in slots resolved for the remaining reads. Require body outcomes
to agree, allowing different discarded locals on a thrown exception.
:::


:::theorem "nat-fragment-export-independence" (parent := "execution") (uses := "nat-fragment-slots, nat-fragment-profile") (lean := "FirBlueprint.Targets.NatFragment.Slots.Aligned.replace, FirBlueprint.Targets.NatFragment.Slots.Aligned.update, FirBlueprint.Targets.NatFragment.Slots.Independent.read, FirBlueprint.Targets.NatFragment.Slots.Independent.write, FirBlueprint.Targets.NatFragment.Slots.Independent.call, FirBlueprint.Targets.NatFragment.Slots.bodyIndependent, FirBlueprint.Targets.NatFragment.EntryProfile.aligned, FirBlueprint.Targets.NatFragment.EntryProfile.sameExport") (autoDeps := false)
At the generated export, changing either unread argument leaves
the entire `Wasm.run` result equal for any store, host, stack tail
and fuel. This equality requires no source run or value relation.
:::
:::proof "nat-fragment-export-independence" (uses := "nat-fragment-compiler-acceptance")
Induct over the generated layout. A read sees equal values, a write
installs the same word, and a call receives the same stack and store.
The export boundary discards local frames on exceptions. Distinct
binder names identify the two parameter slots.
:::


:::definition "nat-fragment-correspondence" (parent := "contracts") (uses := "nat-fragment-source-domain, nat-fragment-first-unpaid, return-post, nat-add-runner") (lean := "FirBlueprint.Targets.NatFragment.SlotRel, FirBlueprint.Targets.NatFragment.RawOutcome, FirBlueprint.Targets.NatFragment.Correspondence") (autoDeps := false)
Relate source and physical values only for parameters that occur
in the read list. Pair the source return criterion with a prediction
for the caller's store and arguments. At positive gas expect either
a related return whose decoder reads the affine answer, or the
exact unpaid request and cursor in the trapped store.
:::


:::theorem "nat-fragment-raw" (parent := "execution") (uses := "nat-fragment-correspondence, nat-fragment-source-rules, nat-fragment-backend-profile, concrete-runtime-relation") (lean := "FirBlueprint.Targets.NatFragment.EntryProfile.rawExport, FirBlueprint.Targets.NatFragment.RawOutcome.success, FirBlueprint.Targets.NatFragment.SlotRel.earlier, FirBlueprint.Targets.NatFragment.EntryProfile.correspondence, FirBlueprint.Targets.NatFragment.natFragmentRaw") (autoDeps := false)
One validated compilation gives this correspondence for all related
runtimes with a valid initial cursor, the installed provider and
represented read arguments. Any source return determines the measured
charge. Target success is then equivalent to positive gas and room
for that charge from the current cursor.
:::
:::proof "nat-fragment-raw" (uses := "nat-fragment-necessary, nat-fragment-export-independence, nat-fragment-source-independence, nat-fragment-decoded-return, nat-fragment-exhaustion, nat-fragment-one-fuel, nat-add-immediate-entry")
Use the entry decoder to obtain natural operands. Supply a checked
zero word for each unread slot. Apply the return or exhaustion theorem
to this pair and transfer the respective runs back to the actual arguments.
The generated body stabilizes at gas one. The {bpref "nat-fragment-double"}[doubling
example] needs no relation at all for its second slot.
:::


## Predicting an invocation from its entry environment

A body starts with a local environment. Its parameter bindings
may be incomplete, and it may already have entries for names
that the code will bind. We can decide whether it returns from
the bindings that the body reads before overwriting them.
This gives a usable alternative to the
{bpref "nat-uniform-incompatible"}[incompatible uniform premises].

:::definition "nat-body-bindings" (parent := "contracts") (uses := "nat-fragment-reads, nat-fragment-computation, nat-fragment-profile") (lean := "FirBlueprint.Targets.NatFragment.Body.argument, FirBlueprint.Targets.NatFragment.Body.left, FirBlueprint.Targets.NatFragment.Body.right, FirBlueprint.Targets.NatFragment.Body.ReadsBound, FirBlueprint.Targets.NatFragment.Body.Prior, FirBlueprint.Targets.NatFragment.Body.Evaluates") (autoDeps := false)
Recover each parameter by lookup, using an erased value for a
missing binding. The decoder ignores unread parameters. For read
parameters, distinguish presence from the requirement that a heap
pointer precede the cursor. The evaluation records both the named
call and the body at their respective fuel thresholds.
:::


:::theorem "nat-body-recover" (parent := "execution") (uses := "nat-body-bindings, nat-fragment-agreement, unified-program-meter") (lean := "FirBlueprint.Targets.NatFragment.Body.mustLookup, FirBlueprint.Targets.NatFragment.Body.boundOfReturn, FirBlueprint.Targets.NatFragment.Body.argBound, FirBlueprint.Targets.NatFragment.Body.boundOfDecode, FirBlueprint.Targets.NatFragment.Body.ReadsBound.agree, FirBlueprint.Targets.NatFragment.Body.measuredEntry, FirBlueprint.Targets.NatFragment.Body.evaluate, FirBlueprint.Targets.NatFragment.Body.recover, FirBlueprint.Targets.NatFragment.Body.returns_iff") (autoDeps := false)
Given the heap lookup bound and the pointer bound for read
arguments, a body returns exactly when decoding succeeds and fuel
covers its advances plus the terminal inspection. A successful
decode gives the named observation and price as well. The named
call uses one extra fuel unit.
:::
:::proof "nat-body-recover" (uses := "nat-fragment-source-independence, nat-fragment-source-domain, nat-fragment-necessary, nat-fragment-call-replay")
Trace each parameter to its first read. Freshness excludes any
intervening write. Conversely, an erased placeholder fails natural
decoding at a read. Compare the body environment with the parameter
row on the in-scope reads, then remove the free entry transition.
:::


:::definition "nat-body-slots" (parent := "contracts") (uses := "nat-body-bindings, nat-fragment-correspondence, lcnf-entry-condition") (lean := "FirBlueprint.Targets.NatFragment.Body.Slots, FirBlueprint.Targets.NatFragment.Body.ParametersOnly") (autoDeps := false)
Each present binding must be represented by its physical slot.
A parameter-only environment contains no other visible names.
:::


:::theorem "nat-body-layout" (parent := "execution") (uses := "nat-body-slots, supported-export-package, concrete-state-relation") (lean := "FirBlueprint.Targets.NatFragment.Body.shape, FirBlueprint.Targets.NatFragment.Body.slot, FirBlueprint.Targets.NatFragment.Body.slots, FirBlueprint.Targets.NatFragment.Body.Slots.prior, FirBlueprint.Targets.NatFragment.Body.rebind") (autoDeps := false)
The supported export has the entry name and two slots. Related
locals imply the pointer bound at every read. With empty reuse
facts we can replace the environment by a parameter-only one
and the arguments by any two slots exactly when those slots
represent the visible bindings.
:::
:::proof "nat-body-layout" (uses := "nat-fragment-generated-row, nat-fragment-compiler-acceptance, nat-fragment-necessary")
Resolve positions zero and one in the complete local row. The
argument stack reverses those slots. The replacement preserves
both local lengths, all heap facts and the installed handler laws.
:::


:::theorem "nat-body-replay" (parent := "execution") (uses := "nat-body-bindings, source-handler-inclusion, nat-source-shape, lcnf-entry-condition") (lean := "FirBlueprint.Targets.NatFragment.Body.included, FirBlueprint.Targets.NatFragment.Body.path, FirBlueprint.Targets.NatFragment.Body.realizes, FirBlueprint.Targets.NatFragment.Body.runs_iff, FirBlueprint.Targets.NatFragment.Body.success_iff") (autoDeps := false)
For an implementation providing addition whose successes agree with
validation, the same body test decides successful return on every
entry. The restricted addition implementation meets both conditions.
:::
:::proof "nat-body-replay" (uses := "source-handler-replay, nat-body-layout, nat-body-recover, nat-rooted-paid, nat-rooted-refinement")
Transfer a successful implementation run by inclusion. In the
opposite direction build the path of admitted steps with the
chosen implementation, then transfer each prefix back by inclusion.
:::


:::definition "nat-body-prediction" (parent := "contracts") (uses := "nat-body-bindings, nat-fragment-formula, source-meter") (lean := "FirBlueprint.Targets.NatFragment.Body.Prediction, FirBlueprint.Targets.NatFragment.Body.predict?, FirBlueprint.Targets.NatFragment.Body.Exact") (autoDeps := false)
Look up the declaration, read the environment and evaluate the
formula. A prediction consists of the minimum body fuel, the
charge and the numerical answer. Exactness relates all three to
the interpreter and its metered execution.
:::


:::theorem "nat-body-test" (parent := "execution") (uses := "nat-body-prediction, nat-body-bindings, lcnf-entry-condition, source-handler-inclusion") (lean := "FirBlueprint.Targets.NatFragment.Body.predict_eq, FirBlueprint.Targets.NatFragment.Body.predict_iff, FirBlueprint.Targets.NatFragment.Body.exactBody, FirBlueprint.Targets.NatFragment.Body.meter") (autoDeps := false)
With the preceding handler conditions, the interpreter returns
a value exactly when a prediction exists within fuel. Its meter
implements the source charge relation on all advances.
:::
:::proof "nat-body-test" (uses := "nat-body-replay, source-handler-replay, unified-meter-exact")
Read the actual parameter identifiers from the declaration.
Replay the successful path at every fuel. An advance of the
restricted handler is also a validation advance, so local
meter exactness applies unchanged.
:::


:::theorem "nat-body-paid" (parent := "execution") (uses := "nat-body-prediction, nat-rooted-invocation, source-guarded-run, unified-invocation-safety, source-handler-inclusion") (lean := "FirBlueprint.Targets.NatFragment.Body.prediction, FirBlueprint.Targets.NatFragment.Body.paid_iff, FirBlueprint.Targets.NatFragment.Body.preservation") (autoDeps := false)
On the supported export with the program's cache row and full
entry, a guarded return exists exactly when the prediction fits
both fuel and reserve. Its byte count is the least safe reserve
at every sufficient fuel. The actual observation determines a
refined export return at the selected ABI, with the predicted
decoded answer. Each positive Wasm depth suffices.
:::
:::proof "nat-body-paid" (uses := "nat-body-test, nat-body-recover, source-meter-safety, nat-rooted-compile, nat-rooted-paid")
Evaluate the decoded pair and identify the price in the
validation meter. Apply meter exactness to the caller's own
implementation. Spend the frame reserve along the admitted
path and identify the result by determinism of the source run.
The {bpref "nat-partial-double"}[partial doubling example]
exercises this conclusion on a frame with one missing binding.
:::


## When the reservation is smaller than the allocation

The frame promises a lower bound on free space. A failed
reserve check alone leaves the Wasm outcome open. We can
decide it from the cursor if the installed table also agrees
on failures. This matters because the frame's refinement
laws cover successful requests.

:::definition "nat-table-compat" (parent := "contracts") (uses := "nat-rooted-handlers, binary-natural-provider") (lean := "FirBlueprint.Targets.NatFragment.Table.Compatible, FirBlueprint.Targets.NatFragment.Table.put, FirBlueprint.Targets.NatFragment.Table.HostPair, FirBlueprint.Targets.NatFragment.Table.Matches, FirBlueprint.Targets.NatFragment.Table.Pair, FirBlueprint.Targets.NatFragment.Table.Same, FirBlueprint.Targets.NatFragment.Table.install") (autoDeps := false)
Compare the installed table with the strict provider at the
generated addition request for every lane array and runtime.
Require equality of the entire result. Relate host results,
continuations and final results by changing just the table
field in each store.
:::


:::theorem "nat-table-exchange" (parent := "execution") (uses := "nat-table-compat, nat-fragment-profile, nat-fragment-correspondence") (lean := "FirBlueprint.Targets.NatFragment.Table.normalized, FirBlueprint.Targets.NatFragment.Table.failure, FirBlueprint.Targets.NatFragment.Table.literalMatches, FirBlueprint.Targets.NatFragment.Table.addMatches, FirBlueprint.Targets.NatFragment.Table.Same.read, FirBlueprint.Targets.NatFragment.Table.Same.write, FirBlueprint.Targets.NatFragment.Table.Same.call, FirBlueprint.Targets.NatFragment.Table.body, FirBlueprint.Targets.NatFragment.Table.sameExport, FirBlueprint.Targets.NatFragment.Table.outcome") (autoDeps := false)
The normalized provider is compatible. At any compatible
table, calling the compiled export at any depth on arbitrary
arguments agrees with installing that table in the result of
the strict run. This preserves traps, messages and the caller
stack tail, even without a source state.
:::
:::proof "nat-table-exchange" (uses := "nat-rooted-refinement, nat-fragment-compiler-acceptance, nat-fragment-export-independence")
Resolve the literal and addition hosts. For the latter, compare
the exact request after the host has checked its arguments.
Lift equality through reads, writes and calls along the code
layout, then through the function boundary.
:::


:::theorem "nat-body-physical" (parent := "execution") (uses := "nat-table-compat, nat-body-prediction, nat-body-slots, concrete-state-relation, source-handler-inclusion") (lean := "FirBlueprint.Targets.NatFragment.Body.runAt, FirBlueprint.Targets.NatFragment.Body.physical") (autoDeps := false)
Given arity, state relatedness, a valid cursor, a compatible
table and a successful prediction, a raw Wasm success occurs
exactly at positive depth with enough space for the predicted
bytes. At every positive depth the run satisfies the complete
return or first unpaid request postcondition.
:::
:::proof "nat-body-physical" (uses := "nat-table-exchange, nat-fragment-raw, nat-fragment-one-fuel, nat-body-test, nat-body-layout")
Recover the represented slots needed by the body. Run the
strict export, exchange tables and use source determinism to
identify the observation. Depth zero cannot return.
:::


:::definition "nat-body-classification" (parent := "contracts") (uses := "nat-body-prediction, nat-fragment-first-unpaid, concrete-export-termination, concrete-export-trap, return-post") (lean := "FirBlueprint.Targets.NatFragment.Body.scan?, FirBlueprint.Targets.NatFragment.Body.Classified") (autoDeps := false)
Scan the demands from the current cursor. Outer absence
means the entry or its inputs could not be decoded. Inner
absence means all requests fit. Classification equates safety
with both a clear scan and a decoded refined return. Its
negation requires a failed scan and the corresponding trap.
:::


:::theorem "nat-body-boundary" (parent := "execution") (uses := "nat-body-classification, nat-table-compat, source-handler-inclusion, lcnf-entry-condition, unified-invocation-safety") (lean := "FirBlueprint.Targets.NatFragment.Body.scan_eq, FirBlueprint.Targets.NatFragment.Body.classify, FirBlueprint.Targets.NatFragment.Body.checked, FirBlueprint.Targets.NatFragment.Body.boundary") (autoDeps := false)
Take a canonical entry with an addition implementation included
in validation, a compatible table and an actual returning FIR
body. Test source safety at the original fuel with all remaining
address space. This classifies the export, including the first
unpaid cursor and natural on failure, even with zero declared
reserve.
:::
:::proof "nat-body-boundary" (uses := "nat-body-test, nat-body-physical, nat-fragment-exhaustion, source-meter-safety")
Identify the scan from the recovered bindings. Its two cases
give termination or a trap from depth one. Determinism
excludes both together. The meter turns the cursor inequality
into source safety for the given run. The
{bpref "nat-pressure-entry"}[three-addition example] exercises
all four possible outcomes.
:::


## Acceptance and preservation for the Core fragment
%%%
tag := "core-fragment-compiler-proof"
htmlSplit := .never
%%%

{name FirBlueprint.Contracts.CoreFragment.CoreProgram}`CoreProgram` specifies
the declaration group and the scoped code for a named entry. Code can return
a scoped variable, branch on a constructor tag, or bind a natural literal,
an object constructor, an object-field projection (`.oproj`) or a saturated
named call (`.fap`). Lookup ranges over the entire group, including the
current declaration, and `Nat.add` is the only permitted external.
Projection operands must be parameters, ordinary let results or `Nat.add`
results.
{name FirBlueprint.Contracts.CoreFragment.checkCoreProgram_iff}`checkCoreProgram_iff`
proves that the Boolean check accepts exactly the programs in this judgment.
{name FirBlueprint.Contracts.CoreFragment.CanonicalCoreProgram}`CanonicalCoreProgram`
independently requires canonical `tobject` annotations for parameters,
results and let binders.

:::theorem "core-fragment-compiler-acceptance" (parent := "compiler") (owner := "w6") (uses := "lcnf_phase_program, abi-kinds-and-carriers, wasm-support-check, symbolic-module-validation") (lean := "FirBlueprint.Targets.CoreFragment.coreFragmentCompilerAcceptance") (autoDeps := false)
Given `CoreProgram p e` and `CanonicalCoreProgram p`, the declaration names
are unique, the program is impure-hygienic and `WasmSupported p` holds.
The source cache table is empty. Production lowering produces a symbolic
module, symbolic validation succeeds, and Talos adaptation and host
resolution succeed on that module.
:::

:::proof "core-fragment-compiler-acceptance"
The source rules and annotations imply the production guard and supply the
typed local rows used by lowering. The resulting module profile accounts for
constructor and case layouts, direct calls and the allowed runtime imports.
Validation, adaptation and resolution use this profile for the actual module.
:::

:::definition "core-fragment-all-object-fields" (parent := "contracts") (owner := "w6") (uses := "source-runtime-model, source-value-forms") (lean := "FirBlueprint.Targets.CoreFragment.AllObjectFields") (autoDeps := false)
`AllObjectFields r` requires every entry in the object-field array of every
constructor cell in the source runtime heap to be an object value. Tagged
objects count as object values. The concrete runtime relation accounts for
how those values are represented.
:::

:::theorem "core-fragment-preservation-refuted" (parent := "execution") (owner := "w6") (uses := "lcnf_phase_program, abi-kinds-and-carriers, symbolic-module-validation, concrete-runtime-relation, named-source-entry, executable_evaluation, concrete-export-termination, return-post") (lean := "FirBlueprint.Targets.CoreFragment.coreFragmentCompilerPreservation_refuted") (autoDeps := false)
The claim that every program satisfying `CoreProgram p e` and
`CanonicalCoreProgram p` has production compiler outputs satisfying
`PreservesCoreExecution` is false. A canonical entry that projects field
zero and returns it has a related, saturated invocation whose source run
returns an erased value at zero allocation cost.
:::

:::proof "core-fragment-preservation-refuted"
Construct related heaps containing a constructor whose field zero is erased.
The source projection reads that field and returns it. The prescribed
`tobject` return relation has no representation for the erased value, so
no adapted module and resolved hosts can satisfy the proposed preservation
contract on this invocation.
:::

:::theorem "core-fragment-universal-preservation" (parent := "execution") (owner := "w6") (uses := "lcnf_phase_program, abi-kinds-and-carriers, symbolic-module-validation, core-fragment-all-object-fields, concrete-runtime-relation, concrete-export-termination, return-post") (lean := "FirBlueprint.Targets.CoreFragment.coreFragmentUniversalPreservation") (autoDeps := false)
For every `CoreProgram p e` with `CanonicalCoreProgram p`, production lowering,
validation, adaptation and host resolution succeed before invocation.
Start with related runtimes, an object-field source heap, related object
arguments, the `Nat.add` provider installed and a clear target failure channel.
Bind the arguments to the named entry's parameters. For any successful
`CoreExecutionBudget` derivation whose allocation charge fits the target
address space, the generated export terminates with the related `tobject`
result and the full return postcondition for the final source runtime.

The {bpref "core-fragment-preservation-refuted"}[erased-field counterexample]
shows why the static rules alone are insufficient. The object-field premise
rules out that invocation and is preserved by the fragment's execution.
:::

:::proof "core-fragment-universal-preservation" (uses := "natural-import-budgeted-step, nat-runtime-implementation")
Use the module profile to find the emitted entry and bind its parameter
slots. Induct on the successful source derivation, maintaining related
locals and runtimes and tracking the remaining allocation budget.
Constructor allocation preserves object-valued fields, so a successful
projection yields an object value. Each call uses the induction hypothesis
for the callee and the continuation, with separate charges for each. This
also covers finite derivations of self-recursive calls. The generated export
returns the represented result with the refined heap, globals, world and trace.
:::

## Which assumptions belong in the result?
%%%
tag := "admission-assumption-audit"
htmlSplit := .never
%%%

A conditional simulation theorem can be correct while leaving almost all of an
application proof to its caller. To measure our progress, we must read the
premises as carefully as the conclusion. The question is not whether the
premises imply the result: that is what a theorem proves. The question is whether
we have independently justified those premises for the program and invocations
we claim to cover.

Our current {bpref "successful-export-property"}[successful-return property]
is unchanged by this audit. It fixes a supported compiled export and quantifies
over related entries and successful source evaluations. Its conclusion is an
actual Wasm export return with the same source observation and the export's
selected result ABI. The following table separates its inputs from the extra
admission assumption used by the existing proof.

:::table +header
*
  * Input or proof obligation
  * What it actually says
  * How it must be justified
*
  * Supported export and cache-name agreement
  * The selected program, lowered/adapted functions, export and cache table agree.
  * Derive these static facts for the actual generated package. They are not additional run-time certificates for users to supply.
*
  * Encoded entry and the {bpref "entry-frame-bundle"}[entry frame]
  * Arity, current source/target representation, reuse facts, ownership, local alignment, budget, cache/closure agreement and installed handler laws.
  * Construct the state-specific conjuncts from explicit admissible inputs and initialization. Prove the bundled handler laws separately for the chosen implementation.
*
  * Source implementation satisfies its external specification
  * Every successful handler response satisfies the chosen relation.
  * Fix an independently meaningful specification and prove conformance. This implication alone does not promise that a handler succeeds.
*
  * {bpref "finite-runtime"}[Finite-runtime law]
  * At every guarded supported current step, reference-count headroom and saturated-closure retention conditions hold where needed.
  * Retained as an explicit execution contract today. It is a quantified law, not merely a numeric bound checked at entry; derive it from reviewed input/resource bounds where possible.
*
  * {bpref "address-space"}[Address-space law]
  * Every admitted advancing code step in a related core fits its current retained budget.
  * Its quantifiers force {bpref "address-space-zero"}[zero recorded cost]. The {bpref "box-writer-vacuity"}[writer] has enough bytes and violates the law. Even a {bpref "nat-constant-run"}[constant export] can fail it because the law admits unrelated code.
*
  * Successful finite source evaluation
  * This particular invocation returns in the source machine.
  * This is the intended antecedent of successful-return preservation. It does not assert target execution or prove source totality.
*
  * Uniform {bpref "admission-interface"}[current-step admission]
  * Every guarded supported current step has the semantic operation evidence and exact cost needed by simulation.
  * An internal proof obligation. It is a premise of the conditional consumer, not part of the public entry condition or a completed program instance.
:::

The checked {bpref "successful-export-from-admission"}[repackaging theorem]
introduces the source conformance and finite-runtime hypotheses but does not use
them directly: it already receives the stronger uniform admission law. This is
not evidence that those conditions are necessary, nor permission to remove them
from the public contract. Their role must be reconsidered when admission is
constructed rather than assumed.

The entry frame deserves particular care. Its integer, natural and scalar
handler-refinement fields quantify over related primitive requests and responses;
they are correctness laws, not facts about one input array. Such laws are a
legitimate boundary for a backend targeting contracted hosts, but they must be
proved for the installed implementation before claiming that implementation's
correctness. They do not establish resident-code linking. Conversely, removing
these laws without replacing their proofs would weaken our justification.

The source conformance predicate {name Fir.LeanIR.Impure.ExternalImpl.Implements}`Implements`
constrains successful calls only. An always-failing implementation can satisfy
it vacuously. The {ref "external-domains"}[external-domain discussion] therefore
separates a meaningful primitive specification, response conformance and
availability on an intended domain. We must also exhibit admitted entries and
successful executions for the intended workload; an empty input domain would
make the application guarantee vacuous.

### An invariant is a proof device, not a new entry certificate

Let $`I(\sigma)` describe concrete facts about the current source environment,
heap and saved callers. Write $`E(\sigma_0,\tau_0)` for the reviewed entry
conditions and $`V(\sigma,\tau)` for the compiler relation at a validated focus.
The intended proof has three distinct obligations:

$$`\begin{aligned}
E(\sigma_0,\tau_0)&\Longrightarrow I(\sigma_0),\\
I(\sigma)\land\sigma\FirSourceStep\sigma'&\Longrightarrow I(\sigma'),\\
I(\sigma)\land V(\sigma,\tau)\land\sigma\FirSourceStep\sigma'
&\Longrightarrow\operatorname{Admission}(\sigma).
\end{aligned}`

The last line abbreviates the existing local readiness-to-admission route;
compiler indices and the separate finite-resource guards are suppressed here,
not removed. The {bpref "source-invariant-laws"}[existing formal interface]
separates readiness from preservation. The Blueprint now tracks
{bpref "source-invariant-entry"}[initialization],
{bpref "source-invariant-preservation"}[preservation] and
{bpref "source-invariant-readiness"}[local readiness] as distinct open results.
The {bpref "nat-source-invariant"}[Nat invariant] gives a concrete
instance. Its {bpref "nat-source-laws"}[checked laws] include local
readiness for every compatible focus and preservation through calls.
Its initialization here uses two natural arguments. The broader
entry contract needs a separate argument.

The definition {bpref "hereditary-source-readiness"}[hereditary readiness]
instead says that *every future finite source successor is ready*. Its
preservation follows immediately by concatenating paths. Assuming it at entry
would relocate the missing semantic proof into a hypothesis. It is useful as an
internal consequence of a proved invariant, but is not an acceptable unexplained
application input. Likewise, choosing $`I` to assert compiler correctness itself
would leave that conclusion inside the initialization obligation.

This constraint applies even when a predicate takes only a source state as its
argument: its definition can still close over a target module or quantify over
future executions. Absence of a visible target-state argument is not a
non-circularity test.

For a concrete example of independent evidence,
{bpref "nat-add-literal-prefix"}[the literal-prefix theorem] derives the Nat
operand domain and handler equation from the actual two literal operations.
Its domain is a conclusion. It does not yet establish preservation through
arbitrary calls, mutations or returns.

### What the existing invariant route does and does not close

{name FirTalos.Concrete.ConcreteSupportedExport.finiteTraceCorrect_of_sourceInvariant}`finiteTraceCorrect_of_sourceInvariant`
constructs finite-prefix correctness from the source invariant laws, their
initial instance, the validated entry frame and the two resource laws.
It provides an existing route for carrying an invariant alongside compiler
validation. The schema-indexed variant additionally follows constructor-schema
transitions and agreement with the active witness.

Finite-prefix correctness alone leaves the terminal result open.
The {bpref "source-invariant-rooted-steps"}[rooted simulation] additionally
retains the selected ABI through each step. The
{bpref "source-invariant-rooted-return"}[terminal bridge] extracts the
exact observed return. In the canonical Nat case the
{bpref "nat-rooted-paid"}[invocation theorem] also replaces uniform
address safety by the actual charge fitting the entry reserve.

Finally, the current {bpref "admission-closure"}[draft admission theorem]
asks for a uniform law from external conformance and finite-runtime safety; it
has no invariant hypothesis. The {bpref "admission-closure-refuted"}[tagged reader]
disproves it. The {bpref "reader-criterion"}[exact entry criterion] for
these readers identifies the successful unbox typing fact missing from
the proposed domain. Do not add readiness,
admission or a stronger entry condition while calling it the same result.

# Why these invariants are needed
%%%
tag := "w6-invariant-design"
%%%

The initializer shows why a compiler invariant has to connect the running
computation to the callers waiting behind it. Allocating a correctly represented
Array is one obligation. Returning it while preserving the caller's reuse
facts is another. The invariant provides the information needed for both,
so that each operation can leave behind a state in which the next operation
is justified.

Representation facts must be precise enough for a value's next use. A producer
can establish one encoding while a later projection, call or return requires
another property of that encoding. The compiler proof has to connect them.
This is the purpose of {bpref "provenance-closure"}[] and the
{ref "provenance-design"}[provenance argument]: they track where the needed
semantic facts come from and why they survive between production and use.

Heap operations add lifetime and resource questions. A mutation needs live
roots and appropriate ownership; reuse needs a valid retained cell and enough
physical room. An allocation needs a finite budget. The fresh initializer
also needs a construction region in which it can build a result before
publishing it to the caller. The {ref "heap-caller-invariant"}[heap and caller
argument] develops this mechanism, while {bpref "heap-miss-closure"}[] identifies
the general lazy-call obligation it must discharge.

Calls and external operations bring these facts together. Arguments and results
must have the encodings expected at their boundaries, saved frames and caches
must be restored appropriately, and external effects must obey their source
and implementation laws. The {ref "admission-coverage"}[operation map] organizes
these cases. A complete proof must derive the relevant facts from supported
compilation and preserve them through execution; the
{ref "w6-formal-catalog"}[formal catalog] records the associated results and
remaining obligations.

# From one step to an executable return
%%%
tag := "w6-proof-mechanism"
%%%

The general execution argument builds a target path by following a given
finite source computation. Its central lemma says that a successful source
step from related states has a matching finite target segment, after which
the states are related again. Once that lemma applies at every intermediate
state, induction can carry the relation all the way to a return.

Entry relation, step matching, finite composition and terminal extraction give
the proof structure. The {bpref "finite-transition-path"}[finite-path definition] is generic over
its transition relation. The concrete
{bpref "ranked-trace-simulation"}[ranked trace simulation] uses the
{bpref "resumable-target-interface"}[abstract target interface] and
{bpref "concrete-prefix-observation"}[prefix observation relation]. A
structured Wasm machine supplies the particular target instance; it is not
the definition of every abstract resumable target.
The instances here are specifically the concrete Wasm relation, generated
code, structured target machine and Talos adequacy. Reusing that structure
with a changed input contract requires proving the affected instances; it does
not preserve their hypotheses automatically.

## 1. Establish the entry relation

The {bpref "supported-export-package"}[static supported-export package]
identifies the source entry, selected export, adapted
function, host environment and result kind. The entry data relate encoded
parameters to the source environment and runtime, and the cache-alignment
condition identifies the globals used by the compiled code. These facts give
$`\FirRooted{A}{w_0}(\sigma_0,\tau_0)` through {bpref "rooted-entry"}[]. The execution
proof therefore starts with the actual compiled entry, rather than a supplied
simulation of its future behavior.

## 2. Match a successful source step

Consider a source step $`\sigma\FirSourceStep\sigma'` from a state related to
$`\tau`. The current-step admission law supplies the semantic facts for the
operation at this validated code point. A separate address-space law ensures
that its admitted resource cost fits the current frame's remaining budget.
For the uniform version this {bpref "address-space-zero"}[forces the charge
to vanish].
Under these laws, {bpref "rooted-step-matching"}[] derives

$$`\begin{aligned}
&\FirRooted{A}{w}(\sigma,\tau)\ \land\ \sigma\FirSourceStep\sigma'\\
&\quad\Longrightarrow\exists m,\tau',w',\quad
 \tau\FirTargetSteps{M}{m}\tau'
 \ \land\ \FirRooted{A}{w'}(\sigma',\tau').
\end{aligned}`

The segment length $`m` can be zero. For example, a source administrative
transition can change its continuation without executing a Wasm instruction.
The theorem controls such stuttering with a natural-valued control rank
$`\kappa`: when the derived match takes zero target steps,

$$`m=0\quad\Longrightarrow\quad\kappa(\sigma')<\kappa(\sigma).`

Strict decrease prevents an infinite consecutive sequence of zero-step matches.
Other source steps may require several target instructions. The rank gives no
uniform bound on the lengths of finite stuttering bursts, and neither machine
uses the other's step count as its fuel.

The matching lemma is
{name FirTalos.Concrete.ConcreteStructuredRootedPreciseCodeGlobalOutcomeAt.advance_of_step}`advance_of_step`;
$`\kappa` is {name FirTalos.Concrete.compilerStructuredControlRank}`compilerStructuredControlRank`.
Its source-step premise and its two uniform laws are essential. Validator
acceptance alone does not establish these semantic and resource facts.

## 3. Compose a finite path

Now follow a finite source path. Apply the matching lemma to its first step,
then to its second step using the relation just produced, and continue by
induction. Concatenating the target segments gives one target path. At each
checkpoint, the new witness relates the new states while the original export
kind $`A` stays fixed.

This is why preservation matters: an intermediate state need not satisfy a
new entry assumption. It satisfies the invariant carried from the preceding
step. The runtime part of that invariant preserves the world and ordered
external trace along each finite prefix. {bpref "rooted-steps"}[] is the
conditional finite-path theorem obtained by this composition.

## 4. Extract the terminal value and use adequacy

A successful source evaluation ends with a yielded value and no source
continuation left to run. The rooted relation then supplies the result's
representation at $`A`. The target may still have administrative labels to
unwind. {bpref "rooted-terminal-extraction"}[] extracts the represented yield
and a supported target frame stack under the same endpoint witness.

Finally, structured-return adequacy unwinds the supported labels and connects
that structured-machine path to executable Talos
termination of the selected export. We have now derived the target execution,
its result representation and its observation from the source evaluation.
This gives the successful-return property through {bpref "conditional-return"}[],
with the existential runtime described in its statement. The path proof chooses
the actual final source runtime to witness that conclusion.

A source fault requires a different terminal argument. The proved
{bpref "conditional-fault"}[] uses a supplied fault certificate to obtain a
refined executable trap. {bpref "fault-closure"}[] must construct that evidence
for general compiler execution; the {ref "fault-safety"}[fault and safety
account] explains the additional boundary.

# What is proved and what remains open
%%%
tag := "w6-theorem-menu"
%%%

The preceding argument distinguishes three kinds of result: an application
property in source Lean, local or conditional compiler execution theorems, and
a complete compiler guarantee for a selected program or all supported programs.
The current proof boundary is summarized below. The formal catalog records each
statement and the trust chapter explains its evidence.

:::table +header
*
  * Claim
  * Guarantee
  * Status and retained premises
*
  * Source stored-compression roundtrip, $`Q_{\mathrm{stored}}`
  * Decoding the compressed source bytes returns the original arbitrary byte array, with an explicit decoder output-size bound.
  * Reviewed theorem source at the pinned lean-zip revision; no fresh external build or Blueprint association. See the {ref "retained-example-boundary"}[source statement].
*
  * {bpref "nat-add-capture-totality"}[Captured Nat source execution]
  * Every pair of decoded Nat arguments returns their sum in five transitions, with separate source-heap preservation and exact runtime-effect results.
  * Checked source theorems. Reusable application evidence; no target refinement follows from them alone.
*
  * {bpref "nat-add-compiler-preservation"}[]
  * Every successful source invocation of the actual captured Nat program yields its actual compiled export's related value and full final runtime on the reviewed input/resource domain.
  * The {bpref "nat-add-preservation-of-lowering"}[conditional theorem] handles the named entry, provider and generated return. The fixed capture discharges its three static compilation hypotheses.
*
  * {bpref "nat-add-export-instance"}[]
  * The generated export returns the encoded sum for every permitted pair of naturals.
  * Checked for represented inputs and for two initial allocations. The {bpref "nat-add-executable"}[runner] also proves the converse for any numeric answer.
*
  * Captured initializer family, $`Q_{\mathrm{init}}`
  * A derived target path matches thirteen source steps and fresh-region publication; the fourteen-step companion restores the rooted validated caller.
  * Genuine local semantic proofs cited as reviewed source evidence. Primitive/handler laws, related callers, cold cache and finite headroom remain inputs; neither theorem proves the whole export. The {ref "worked-retained-initializer"}[worked proof] follows the actual states and lemma composition.
*
  * {bpref "rooted-steps"}[] and {bpref "conditional-return"}[]
  * Every finite source prefix has a matching target path; a successful source evaluation yields an actual export return with the selected ABI and exact observation.
  * Proved conditional theorems. Uniform compiler admission, address-space safety and the existing entry/cache/arity conditions are supplied.
*
  * {bpref "stored-export-instance"}[]
  * $`\FirSuccess{p_{\mathrm{stored}}}` for the selected captured program, universally over its allowed inputs.
  * Open. First construct this program's semantic facts and use the proved conditional consumer; the unfinished general theorem is not a prerequisite.
*
  * {bpref "validated-return"}[]
  * Refuted for supported compiled exports with unrestricted related entries.
  * Local composition uses an admitted premise. Static compilation evidence allows the wrong-kind input.
*
  * Faults, closed exports and resident linking
  * {bpref "conditional-fault"}[] proves a refined executable trap from a supplied certificate. {bpref "closed-export"}[] would combine prefixes, returns and faults; {bpref "resident-linking"}[] adds installed implementations.
  * The certificate consumer is proved; general fault construction and both extensions are open. Linking and released-byte correctness require their own bridges.
:::
