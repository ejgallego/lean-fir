import Verso
import VersoManual
import VersoBlueprint
import FirBlueprint.Notation
import FirBlueprint.Chapters.W6
import FirBlueprint.RetainedInitializerScene

open Verso.Genre Verso.Genre.Manual Informal
open Verso.Genre.Manual.InlineLean

#doc (Manual) "From the selected program to a compiler theorem" =>
%%%
tag := "compiler-proof"
%%%

The worked theorems derive paths for specific programs and blocks. A whole
selected-program theorem must assemble them for every allowed input, including
every operation and intermediate state the program can reach. We begin with
that instance route, then explain the finite simulation argument it can use.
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

The larger application is stored compression; the next complete experiment is
the smaller {bpref "nat-add-export-instance"}[Nat-add export]. The Lean function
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
through nested heap misses. The existing source-invariant route is another candidate; the
{ref "admission-assumption-audit"}[assumption audit] separates its available
finite-prefix machinery from the still-open exact-return connection.

These obligations motivate the {bpref "compiler-return-preservation"}[general
return-preservation theorem]. Its input contract must include independently
specified source validity and backend support, as well as the reviewed
invocation domain. Static package assembly alone does not justify those
semantic input conditions or imply the existing broader body property.
The general proof must derive compiler admission and maintain the representation
and heap facts internally. {bpref "successful-export-from-admission"}[] gives
the checked conditional repackaging for an explicit external specification;
{bpref "validated-return"}[] is a local assembly specialized to the draft
external specification, while {bpref "external-spec"}[] and
{bpref "admission-closure"}[] remain unfinished.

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
current conditional theorem remain unchanged. The same domain comparison is
required before applying the existing
{bpref "source-invariant-rooted-return"}[body-return proof plan]; it is not
automatically a theorem about a newly narrowed domain.

### Prove acceptance separately from preservation

Write $`\mathcal C_B(p,e)` for the actual lowering/adaptation pipeline and
selected export construction, including the fixed primitive-resolution policy.
This is schematic notation for those existing equations, not a new compiler.
For fixed signatures $`\Sigma` and backend profile $`B`, abbreviate the proposed
source and support judgments by $`V_\Sigma(p)` and $`S_B(p,\Sigma)`.

:::theorem "compiler-input-acceptance" (parent := "frontier") (owner := "w6") (tags := "open, statement-review") (uses := "compilation-source-contract, compilation-backend-domain, supported-export-package")
For every program in the reviewed source-valid and backend-supported domain,
and each selected entry allowed by the export policy, prove that the actual
pipeline succeeds and supplies its generated export package:
$$`V_\Sigma(p)\land S_B(p,\Sigma)
\quad\Longrightarrow\quad
\exists M,\hat e,A,\quad
\mathcal C_B(p,e)=\operatorname{ok}(M,\hat e,A).`
The fixed backend policy must include availability and signatures of the
primitive imports it supports. The output module and ABI are obtained from
this pipeline, before choosing invocation arguments. No semantic preservation
or runtime-implementation correctness follows just from this equation.
:::
:::proof "compiler-input-acceptance"
First establish the concrete lowering, validation, adaptation and resolution
equations for the selected capture. Only then generalize to the specified
fragment. Use the existing source-check implications without treating
`WasmSupported` as a proof that all subsequent stages succeed.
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
Preserve the remaining-budget relation along the source invariant. The current
resource interfaces quantify over guarded compiler focuses; a bound for one
entry's reachable states does not establish that stronger uniform law. Prove
the required uniform statement or review an execution-scoped consumer before
claiming that the bound discharges its premises. Do not put readiness or the
whole return theorem inside the resource condition.
:::

The existing execution contracts remain useful conditional interfaces. This
new obligation asks for a justified way to obtain the needed resource facts
for a concrete workload. In particular, two arbitrary mathematical naturals
need not fit one fixed finite Wasm memory; the Nat example must state its
representation and capacity bounds and exhibit inputs satisfying them.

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
Internal nullary calls still need their ordinary cache/persistence proofs.

### The first arithmetic endpoint

The {bpref "nat-add-capture"}[actual capture] fixes $`p_+` and its selected
two-argument entry $`e_+`. Its
{bpref "nat-add-capture-shape"}[checked shape] is one binary `Nat.add` let
followed by return, with borrowed parameters in both declarations and no RC
instructions. It fits the {bpref "nat-fragment-source-rules"}[proposed
fragment] with no literal lets. The
{ref "nat-add-capture-walkthrough"}[capture walkthrough] separates these
structural facts from the open semantic, backend and invocation obligations.

:::theorem "nat-add-capture-totality" (parent := "frontier") (owner := "w6") (tags := "open, statement-review") (uses := "nat-add-capture, nat-fragment-entry-meaning, named-source-entry, executable_evaluation, nat-add-contract")
For the fixed captured program $`p_+` and entry $`e_+`, every pair of source
values denoting naturals $`a,b` in a source runtime satisfying the reviewed
Nat-entry and freshness conditions has a finite successful named execution
using the actual validation external implementation.
Its returned value denotes $`a+b` in the final runtime, with the heap, world and
trace effects prescribed by the
actual source machine and Nat handler. This is a source theorem, before any
finite target-memory restriction; no source-success hypothesis is assumed.
Its precise valid-entry domain and Lean statement remain open. A diagnostic
source state accepted by the decoder alone is not thereby a permitted public
invocation or a valid concrete entry.
:::
:::proof "nat-add-capture-totality" (uses := "nat-add-capture-shape, nat-add-capture-entry-staging, nat-add-realization")
Use the checked named-entry and staging equations, establish the handler
domain from the supplied natural values, then prove request preparation,
response, binding and return for these actual declarations. Preserve source
freshness and operand denotations through any result allocation. The borrowed
operands may alias; this body has no decrement requiring ownership consumption.
The handler theorem establishes availability on the Nat domain as well as the
sum, but its composition into this whole source execution remains open.
:::

:::theorem "nat-runtime-implementation" (parent := "frontier") (owner := "w6") (tags := "open, statement-review") (uses := "nat-add-contract, entry-frame-bundle, concrete-runtime-relation, physical-value-relation")
For the actual primitive implementations installed by the Nat example's
resolved host environment, prove the implementation laws required by its
return proof. In particular, relate the physical Nat result, allocation and
failure channel to the source arithmetic contract on represented inputs.
Source handler conformance alone is insufficient. If the chosen entry frame
requires additional integer or scalar handler laws, discharge those fields
as well or review a narrower consumer; do not assume them silently.
:::
:::proof "nat-runtime-implementation" (uses := "nat-add-realization")
Use the checked source Nat contract and inspect the actual resolved concrete
handler and its encoding/allocation behavior. Match the same representation
bounds and installed implementation throughout. This is a host-model theorem;
resident Wasm helper linking remains a separate boundary.
:::

:::theorem "nat-add-export-instance" (parent := "execution") (owner := "w6") (tags := "open, statement-review") (priority := "high") (uses := "nat-add-capture, nat-fragment-backend-profile, compiler-invocation-domain, concrete-export-termination, return-post")
Compile the actual selected Nat-add capture once and fix its resulting module,
export and ABI. For every pair of naturals $`a,b` and every invocation satisfying
the reviewed representation and explicit resource conditions, calling that
export terminates with a representation of $`a+b` and the specified final-runtime
relation. Exhibit a concrete permitted invocation. No source-success,
compiler-admission or future-readiness premise remains in this instance theorem.
The capture is fixed; successful compilation, exact input bounds and the
formal statement are still open.
:::
:::proof "nat-add-export-instance" (uses := "nat-add-capture-totality, nat-runtime-implementation, compilation-evidence-soundness, compiler-entry-construction, compiler-resource-adequacy, compiler-named-entry-bridge, nat-add-site")
Establish the actual compilation equations and construct an independent
fixed-program execution proof using the listed obligations. Prove the installed
primitive laws and combine the execution proof with source totality. Later the
same statement may follow from
{bpref "compiler-return-preservation"}[general preservation] and
{bpref "compiler-input-acceptance"}[general acceptance]; those future
specializations are prose links, not prerequisites of the first instance.
Compare the typed input domain explicitly with `P_success` rather than claiming
the broader property as a consequence of a narrower Nat theorem.
:::

## Compilation inputs and the first complete experiment
%%%
tag := "compilation-input-plan"
htmlSplit := .never
%%%

The backend needs a precise account of the programs it accepts before we choose
an invariant for their executions. Three existing notions answer different
questions. {name Fir.LeanIR.CheckedImpureProgram}`CheckedImpureProgram` records
unique declaration names and impure hygiene. {bpref "wasm-support-check"}[Wasm
support] checks declaration hygiene, operation support, closure flow and reuse
capacity; it does not establish unique top-level declaration names.
Successful {name Fir.Wasm.lowerSupported}`lowerSupported` is an equation about
an actual compiler result. It runs declaration validation and lowering; the
production supported-export constructor still asks separately for closure-flow
safety, adaptation, host resolution and the selected declaration/result facts.
These notions must not be treated as interchangeable preconditions.

The proposed contract has two layers, with schematic names pending review:
$`\operatorname{SourceValid}(p,\Sigma,c)` and
$`\operatorname{BackendSupported}(p,\Sigma,T)`. Here $`p` is the final impure
LCNF program, $`\Sigma` records semantic signatures and constructor information,
$`c` is finite source evidence, and $`T` is the backend configuration and supported
operation profile. These are planned judgments, not new Lean declarations or
claims about what today's checker proves.

:::table +header
*
  * Boundary
  * Intended content
  * Excluded content
*
  * {bpref "compilation-source-contract"}[Source validity]
  * Names/scope, declaration and call consistency, semantic value/field/closure typing, and the source ownership or reuse discipline needed by the chosen slice.
  * Target executions, global admission, or a certificate that all future source states are ready.
*
  * {bpref "compilation-backend-domain"}[Backend support]
  * Supported operations, representations, calling conventions, closure treatment, reuse restrictions and declared primitive interface for this backend configuration.
  * Correctness of installed handlers or sufficient memory for a particular run.
*
  * Invocation domain
  * Arguments with the required semantic types, valid represented initial heap/ownership, permitted cache state and explicit resource conditions.
  * Compiler acceptance or an unexplained per-invocation proof of semantic preservation.
*
  * Compilation result and implementation
  * Actual lowering/adaptation equations, the selected export/ABI, validated output and correspondence of resolved/installed primitives.
  * These are not all properties of the input syntax; prove them at their respective pipeline and implementation boundaries.
:::

Impure annotations alone may not carry the information needed by source
validity. A `tobject` can represent a natural, an array or another object; a
common physical carrier does not establish the semantic type required by a
particular operation. Prefer a small explicit typing/provenance judgment, with
finite evidence that an upstream producer can supply and a checker can verify.
The evidence must describe syntax and current-value types through concrete
rules. Its soundness theorem must establish initialization and preservation;
packaging those desired theorems as evidence fields would not solve the problem.
For the first slice, keep the rules small rather than designing a complete
inference algorithm for erased LCNF.

### Ordered milestones and exit criteria

1. *Inventory the existing checks.* Map names, hygiene, parameter/result
   classification, call/closure flow, reuse, lowering, output validation and
   host resolution to their actual definitions and theorem consumers. Record
   implications already proved, missing proof interfaces and checks that are
   genuinely additional. Exit: one reviewed map, with no claim that
   `lowerSupported` success equals source semantic validity.
2. *Specify the first source and backend domains.* Write concrete rules for a
   small Nat fragment: parameters, literal production, variable binding,
   `Nat.add` and return. Specify semantic signatures separately from ABI lanes.
   Decide what finite evidence survives erasure, how it is checked, and what
   remains unsupported. Exit: an independent mathematical meaning for each
   rule and a statement of checker soundness; no `sorry`-backed claim of a
   finished contract.
3. *Choose an actual capture and boundary cases.* Capture a two-argument Nat
   addition function so constant folding cannot turn the test into a literal
   return. Inspect the actual final code before committing to its shape. Use
   the UInt64 identity as a simpler control. Include small/large Nat operands,
   malformed or dead natural references, an object of the wrong semantic
   family with the same ABI carrier, bad arity and duplicate/unbound names.
   Specify which source, backend or invocation rule handles each case; executable
   tests are evidence, not checker-soundness proofs.
4. *Construct entry and prove the source rules.* From the explicit Nat input
   domain, construct the real source environment and represented target entry.
   Prove the finite evidence sound, initialize the chosen current-state
   invariant, preserve it through the actual captured body and derive local
   readiness. Exit: the handler domain and other admission facts are conclusions,
   rather than caller-provided certificates. The resource bounds and installed
   handler laws still have their separately named justifications.
5. *Close the generated export.* Establish actual compilation/package equations
   for that same capture, then connect the invariant route to exact rooted
   return. Exit: a theorem about the generated Wasm export, with the selected
   ABI and exact source observation, containing no free admission/readiness
   premise. Check its compiled axiom footprint and derive an explicit admitted
   invocation so the domain is demonstrably nonempty.
6. *Generalize only the rules exercised.* Extend the contract and preservation
   argument to another producer or control-flow case before taking on stored
   compression. The existing literal-prefix theorem is a reusable ingredient;
   it is not evidence that the chosen capture has that literal prefix.

Milestones 1–2 now have their {ref "nat-input-rules"}[mathematical specification]
and check map; their Lean checker and soundness proof remain open. Compilation *success*
from an admissible input is a separate totality theorem; semantic preservation
conditional on an actual successful compilation is another. We should state
both goals explicitly and initially prove the latter for the selected capture,
without pretending that the current support check already ensures all later
pipeline stages succeed.

A sharper Nat input domain may be narrower than the current
{bpref "successful-export-property"}[successful-export property's] entry frame.
Compare them explicitly. If the new example theorem quantifies only over typed
Nat entries, give that scope its own statement; do not report it as a proof of
the broader existing property. Any general contract revision needs a reviewed
old/new domain comparison, including an explanation of rejected inputs.

Blueprint work owns this exposition, graph and example acceptance criteria.
Shared source judgments, checker changes and production theorem interfaces need
their existing owners' review. Cross-thread coordination is currently paused;
this plan does not assign another lane work or authorize a shared-contract edit.

## Check map and first Nat-fragment rules
%%%
tag := "nat-input-rules"
htmlSplit := .never
%%%

This section supplies the first two deliverables of the action plan: a map of
the current checks and a concrete mathematical proposal for a deliberately
small fragment. The proposed rules have no new Lean implementation yet. The
checker, soundness proof and capture experiment remain open.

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

The first proposed whole-program fragment contains exactly two distinct named
declarations: a selected two-parameter code entry $`e` and the two-parameter
external declaration `Nat.add`. Both semantic signatures are fixed as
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
this syntax does not establish the open source judgment's soundness or any
production backend check.

Let $`\Gamma` be the finite set of in-scope binder names, all assigned semantic
type $`\mathbb N`. Parameter names are distinct. Every let introduces a name
fresh in $`\Gamma`, so the following rules use the same name-based binding
identity as the source environment. The notation abbreviates the actual
`LCNF.Code.let`, `LCNF.LetValue.lit`, `LCNF.LetValue.fap`, `LCNF.Arg.fvar` and
`LCNF.Code.return` constructors; it does not define a replacement interpreter.

{bpref "nat-fragment-source-rules"}[The proposed source judgment] has three rules:
$$`\frac{x\in\Gamma}{\Gamma\vdash\mathsf{return}\ x:\mathbb N}
\qquad
\frac{n\in\mathbb N\quad z\notin\Gamma\quad
\Gamma\cup\{z\}\vdash c:\mathbb N}
{\Gamma\vdash\mathsf{let}\ z:=n;\ c:\mathbb N}`
$$`\frac{x,y\in\Gamma\quad z\notin\Gamma\quad
\Sigma(\mathsf{Nat.add})=(\mathbb N,\mathbb N)\to\mathbb N\quad
\Gamma\cup\{z\}\vdash c:\mathbb N}
{\Gamma\vdash\mathsf{let}\ z:=\mathsf{Nat.add}(x,y);\ c:\mathbb N}.`
The two operands may be the same variable: addition reads them without mutating
the input objects. Variable use is membership in $`\Gamma`; there is no
separate alias-let or closure-call rule in this first fragment.

Whole-program validity additionally checks the two-declaration shape, names,
parameter arities, extern/code forms and existing hygiene. Initialize
$`\Gamma` with the entry's two parameter names. For this small fragment,
the syntax and fixed signatures determine the derivation: an extra producer-
supplied certificate is unnecessary. A total structural checker can return
this finite derivation or a local rejection. Its soundness proof must connect
the rules to the production source semantics. Wider erased fragments may
need additional evidence; we do not require a general inference algorithm now.

### Backend profile and invocation meaning are different predicates

The proposed {bpref "nat-fragment-backend-profile"}[backend profile] requires
the canonical impure `tobject` type expressions on the entry and external
parameters/results and on every local binder in the fragment, together with
the existing `WasmSupported p` check. Keep name uniqueness explicit on the
source side. This conservative profile deliberately retains the production
support check even where the syntax rules may eventually imply parts of it.
The implication must be proved before dropping a redundant check. Successful
lowering, symbolic validation, adaptation and resolution are output equations,
not fields smuggled into this input-only profile.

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
$`s.\mathrm{nextLocation}`. These are present-state facts; they mention no
future execution. They ensure that allocating at the cursor cannot shadow an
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

### The semantic obligations generated by these rules

A literal rule must produce the stated natural and preserve realization of
all old variables. An addition rule must read two realized naturals, construct
the actual request after lookup/arity processing, apply the fixed validation
handler's proved Nat contract, and bind a result denoting their sum. The
canonical response only allocates a fresh natural when needed and retains the
world; the actual resumption appends its event. The return rule reads the
realized natural. Freshness and the environment relation must survive every
one of these transitions.

An addition let passes through call staging, request preparation, external
resumption and the saved bind frame. The future invariant therefore needs
explicit cases for these current controls and their saved environments; a
rule about ordinary code alone is not a preservation theorem. The argument
must handle arbitrary represented natural operands, not just the two-literal
producer already proved. Old locals remain valid after allocating a result
because of the explicit freshness condition, not because handler success is
assumed.

The evidence-soundness task now has a concrete first specification: prove the
structural checker constructs the source derivation, prove these rules preserve
the source realization through the actual phases, and derive the required
compiler readiness using the independently checked backend profile. Exact
allocation costs and installed-handler refinement remain their own obligations.
No checker, preservation theorem, all-input source evaluation or compiled
Nat-add export theorem is claimed complete by this mathematical specification.
The separate capture/shape and entry/staging equations are now checked.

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
  * Every guarded admitted step's exact allocation cost fits its current retained budget.
  * Also retained as a quantified execution contract. An initial heap budget alone does not establish this law for an entire computation.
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
The invariant must be chosen and these implications proved for the selected
program. An arbitrary predicate parameter with assumed laws is only an interface.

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

This endpoint is not the rooted successful-return theorem. In particular,
{bpref "prefix-contract"}[finite-prefix correctness] does not itself constrain
the terminal return value at the selected export ABI. The open
{bpref "source-invariant-rooted-return"}[rooted-return connection] must preserve
that ABI, exact source observation and actual executable export conclusion.
No new standard-only trust claim is made for the invariant-route endpoints here;
the compiled endpoint audit remains separate.

Finally, the current {bpref "admission-closure"}[draft admission theorem]
asks for a uniform law from external conformance and finite-runtime safety; it
has no invariant hypothesis. This audit neither proves that statement possible
nor silently replaces it. If the current allowed entries do not supply enough
semantic information to initialize the proposed invariant, record the exact
missing fact and review a versioned contract change. Do not add readiness,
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
  * Eventually, $`\forall p,\ H(p)\Longrightarrow \FirSuccess{p}` for supported compiled exports.
  * Local composition is checked, but the external specification and admission construction are explicit holes. $`H` is static supported-export/compilation evidence; compiler-owned admission must be derived.
*
  * Faults, closed exports and resident linking
  * {bpref "conditional-fault"}[] proves a refined executable trap from a supplied certificate. {bpref "closed-export"}[] would combine prefixes, returns and faults; {bpref "resident-linking"}[] adds installed implementations.
  * The certificate consumer is proved; general fault construction and both extensions are open. Linking and released-byte correctness require their own bridges.
:::
