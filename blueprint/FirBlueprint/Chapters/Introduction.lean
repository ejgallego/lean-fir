import Verso
import VersoManual
import VersoBlueprint
import FirBlueprint.Notation
import FirBlueprint.Chapters.W6
import FirBlueprint.RetainedInitializerScene

open Verso.Genre Verso.Genre.Manual Informal
open Verso.Genre.Manual.InlineLean

#doc (Manual) "Guarantees, scope and proof strategy" =>
%%%
tag := "compiler-argument"
%%%

FIR takes programs in the {bpref "lcnf_phase_program"}[final impure form] of
*Lean Compiler Normal Form* (LCNF) and compiles them to WebAssembly (Wasm).
At this late compiler stage, allocation, mutation and reference counting are
explicit. This paper studies whether running the generated code preserves the
behavior of the program given to FIR.

As a simple illustration, consider a function that takes a 64-bit unsigned
integer, Lean's `UInt64`, and returns it unchanged. Its intermediate code
returns the supplied number. The compiled module exposes a callable function,
called an *export*, whose argument is a Wasm encoding of that number. Does
calling this export return the corresponding number? We want an answer for
every permitted input. The {bpref "uint64-identity-fixture"}[captured identity]
below fixes the source program and its parameter; the
{bpref "uint64-identity-export-instance"}[export goal] states that all-input claim.

To compare these executions, we first specify how each program runs. The
source machine executes the intermediate code with
{bpref "machine_semantic_domains"}[values and a heap of objects]; the
{ref "w6-machines"}[target machine] executes Wasm with numeric words and linear
memory. The identity example needs a correspondence between the source number
and its Wasm encoding. For an Array result, the proof must also explain which
memory represents the Array and its contents. When a program performs external
operations, it must account for their
{bpref "machine_observation_projection"}[observable effects] too.

The desired guarantee is this: whenever the source computation returns after
finitely many steps, the compiled export also returns a representation of the
same value and preserves the observable external effects. The initial
arguments and memory must represent the source data, and the operations and
resources used by the run must meet their contracts. The export's result
encoding is fixed before execution. This claim does not assert that the source
terminates on every input. The {bpref "compiler-return-preservation"}[intended
public theorem] below makes its assumptions explicit; the
{bpref "successful-export-property"}[current formal property] describes the
existing body-level endpoint. The {bpref "successful-export-refuted"}[scalar
reader counterexample] shows that validation and the current entry frame
alone permit calls with the wrong boxed value. The intended theorem needs
an independent input domain that accounts for the types of reached reads.
It also needs resources scoped to the invocation. The
{bpref "box-writer-vacuity"}[boxing example] can pay for its allocation
but fails the uniform address-space assumption. Even the
{bpref "nat-constant-run"}[constant-seven export] fails it, since
the law covers {bpref "address-local-code"}[locally adapted code]
that the export never runs.

A *capture* records the declarations and code at this LCNF boundary. The
source machine executes that {bpref "lcnf_program_strata"}[captured program].
Proving that earlier compiler passes and capture preserve the behavior of the
original Lean program is a separate obligation.

Three questions distinguish the results. Which programs vary? What evidence
of source execution does the caller supply? Which Wasm module runs?

:::table +header
*
  * Result
  * Source evidence
  * Target guarantee
*
  * {bpref "conditional-return"}[Conditional return] for a supported export
  * A successful interpreter evaluation of the selected body, with current-step admission, address-space safety and a related entry.
  * The adapted export terminates at the selected ABI with a {bpref "return-post"}[related result and runtime].
*
  * {bpref "nat-fragment-compiler-preservation"}[Every canonical Nat program] of literals, additions and return
  * A successful named call with represented inputs, an installed provider and space for the whole body.
  * Compilation succeeds and the adapted export preserves that call, including its ordered effects.
*
  * {bpref "nat-fragment-raw"}[Canonical Nat calls on the caller's own arguments]
  * Related runtimes, a valid cursor, the provider and representation only for parameters the body actually reads.
  * The decoder and fuel decide source return. On return, the charge determines target success or the first unpaid request at positive gas.
*
  * {bpref "nat-fragment-executable"}[The same fragment from mathematical inputs]
  * Two natural numbers, the host provider and a Talos fuel bound.
  * The runner returns the affine answer exactly for positive fuel and sufficient total space. The {bpref "nat-fragment-diagonal"}[four-let example] gives an exact input-width cutoff.
*
  * {bpref "unified-run-preservation"}[Unified programs with positive-arity entries]
  * A successful, exactly saturated named call with {bpref "unified-invocation-safety"}[safe operations and enough space], related arguments and an admissible initial store.
  * One validated compilation works for all such calls. The adapted export returns a related value and realizes the observed heap, world and trace.
*
  * {bpref "nat-fragment-wasm-bytes"}[Closed Nat binaries] within the encoding bounds
  * Immediate inputs and a successful evaluation by the fragment's bounded evaluator.
  * The proof constructs a named source run and a run of the decoded bytes with no host imports. They agree on the result.
:::

The {bpref "captured-list-algorithms"}[captured list programs] compute
length and sum. For the {bpref "resident-list-agreement"}[closed binaries],
a reader checks the calling memory and constructs the source input. Both
source calls need {bpref "captured-source-fuel"}[five units of fuel plus
eleven per element]. The decoded length export covers every recognized
list. The immediate sum export requires that the sum fit. For three
larger results, a {bpref "resident-sum-frontier"}[separate binary]
accounts for every byte of the change in the allocation cursor.

The {bpref "captured-length-zero"}[length calculation] always fits in
the immediate range on a related Wasm32 heap. The
{bpref "unified-array-extension"}[unified proof] handles those programs alongside
programs that use dynamic Arrays. The {bpref "unified-measured-preservation"}[metered theorem]
computes the required reserve as the source executes. For {bpref "nat-add-wasm-bytes"}[immediate
Nat addition], the proof follows the production bytes through decoding. The
decoded module adds 20 and 22 and returns the tagged representation of 42.

A {bpref "core-fragment-preservation-refuted"}[checked counterexample] explains
why the entry conditions matter. Projecting an erased field defeats the static
Core checks alone. The {bpref "core-fragment-universal-preservation"}[Core
theorem] therefore requires an {bpref "core-fragment-all-object-fields"}[object-field
invariant] at entry.

The {ref "source-machine"}[source specification] defines the machine, and
{ref "source-execution"}[effects and observations] describe its public
behavior. We then introduce {ref "target-refinement"}[the target and its
relation to the source], follow
{ref "concrete-literal-walkthrough"}[a literal through a concrete Wasm export],
and assemble {ref "compiler-proof"}[the selected-program and general arguments].
A different compiler can connect at the same LCNF boundary by proving the
required syntax, runtime, ownership and operation contracts; changes to those
contracts may require new backend proofs. The
{ref "source-disposition-inventory"}[definition and evidence map] identifies
the operative interfaces, research proposals and historical accounts.

# Which programs and which correctness claim?
%%%
tag := "paper-program-scope"
%%%

## The intended theorem
%%%
tag := "main-compiler-theorem"
htmlSplit := .never
%%%

Fix a program $`p` in final impure LCNF and one of its code entries $`e`.
Let $`\Sigma` give the semantic signatures of its operations, and let $`B`
fix the backend's ABI, supported constructs and import signatures. Separately
fix a {bpref "compiler-runtime-interface"}[behavioral primitive contract]
$`\mathcal R` for $`\Sigma`. Compilation produces
an actual Wasm module $`M`, selected export $`\hat e` and result ABI $`A`.
These are fixed before an invocation's arguments are chosen.

The argument has three modules: the compiler validates and translates LCNF;
a runtime module proves its primitive laws; an invocation supplies represented
data and finite resources. Their seven fact categories have different roles:

:::table +header
*
  * Module and condition
  * Meaning
*
  * Compiler: {bpref "compilation-source-contract"}[source validity]
  * Unique declarations, scoped binders, semantic operation types and arities, and explicit borrow/ownership rules for the selected final impure LCNF fragment.
*
  * Compiler: {bpref "compilation-backend-domain"}[backend requirements]
  * Supported constructs, annotations, calling conventions and primitive import signatures for $`B`. General count and encoding limits need separately reviewed clauses; they are not supplied by today's support check.
*
  * Compiler: actual output
  * The lowering, validation, adaptation and resolution equations identify one module, export and ABI. Acceptance proves these outputs exist; preservation uses those same outputs.
*
  * Runtime: fixed specification $`\mathcal R`
  * Semantic request domains, result/effect and ownership-frame clauses, and local resource demands. These describe operations independently of a chosen handler.
*
  * Runtime: implementation and installation
  * Successful source responses conform to $`\mathcal R` on its specified operation domain. A separately proved local relation matches that source implementation $`I` to target $`J`, and the invocation installs the same $`J`. Domain membership follows from typed current data and the invariant; any source availability needed by the readiness argument is a separate primitive law.
*
  * Invocation: {bpref "compiler-invocation-domain"}[current representation]
  * Typed arguments and related current source/target states, including heap, ownership, cache policy and generated entry layout.
*
  * Invocation: resources
  * Explicit capacity and finite-count conditions from current data and input sizes, with a proof that they imply the execution consumer's resource laws.
:::

:::theorem "compiler-return-preservation" (parent := "execution") (owner := "w6") (tags := "open, statement-review") (priority := "high") (uses := "compilation-source-contract, compilation-backend-domain, compiler-runtime-interface, compiler-invocation-domain, named-source-entry, concrete-export-termination, return-post")
Fix $`\Sigma,B,\mathcal R`. The intended compiler theorem is parametric in a
source implementation $`I` whose successful responses conform to $`\mathcal R`
on the specified operation domain, and an installed target
implementation $`J` satisfying the independent local pair-refinement law.
For the current readiness-based proof route, also assume $`I` is available on
the specified domains. This is a separately justified source-primitive law,
not static validation or whole-program termination. The more general scope
remains under review; the checked Nat handler law supplies this premise.
For every
source-valid, backend-supported program and its actual successful compilation,
every permitted invocation that returns in the source machine under $`I`
also returns through the generated Wasm export. Its result represents the
source value at the export's fixed ABI, and its final runtime satisfies the
same return postcondition, including world and ordered external effects.
The runtime laws, installation alignment and usable resource condition remain
explicit assumptions; compiler admission and the target path are derived.

The first proposed named-call domain uses exactly saturated code entries with
at least one parameter. It excludes nullary top-level calls until their cache
behavior has a compatible export interface. This restriction concerns the
public call boundary; it does not exclude internal nullary calls from every
program. The formal input domain and theorem remain to be completed.
:::
:::proof "compiler-return-preservation" (uses := "compilation-evidence-soundness, compiler-entry-construction, compiler-resource-adequacy, compiler-named-entry-bridge, source-invariant-entry, source-invariant-preservation, source-invariant-readiness")
Construct the actual compilation package and entry relation, establish a
current-state invariant, and prove its preservation and local readiness.
Connect the resulting body simulation to executable return at the same input
domain, then use the named-entry bridge. Compiler admission is derived in this
argument. The proof constructs invariant preservation, local readiness and the
target execution; successful source execution remains the theorem's antecedent.
The existing broader body property is usable only after checking that its
input quantification matches; a theorem for typed entries alone does not prove it.
:::

A runtime theorem proves those local laws once for a chosen pair $`I_0,J_0`;
composing it with the compiler theorem gives the concrete endpoint. Merely having both
implementations satisfy a nondeterministic response specification does not
prove that they match: the local law must relate the actual source response to
the target result. This modular theorem and its formal factorization remain
open. Current concrete packages fix their resolved host environment, and the
existing runtime laws relate implementations within that environment; no
checked theorem over arbitrary host providers is claimed. Resident-code
implementation and linking add their own later proofs.

Write $`s_0` and $`t_0` for the complete source and target invocation data,
including arguments and initial runtime/store. Under the preceding conditions,
the conclusion is

$$`s_0\Downarrow_{p,e}(v,s_f)
\quad\Longrightarrow\quad
\exists w,t_f,\quad
 t_0\Downarrow_{M,\hat e}(w,t_f)\ \land\
 R_A\bigl((v,s_f),(w,t_f)\bigr).`

Here $`\Downarrow` denotes a finite successful execution. The relation
$`R_A` requires a represented result and related final runtimes under one
witness, with a clear target failure channel. It preserves the observable
world and relates the ordered external traces; it does not require identical
physical heaps. The target assertion means actual
{bpref "concrete-export-termination"}[executable export termination].

Compilation success is a separate goal: the
{bpref "compiler-input-acceptance"}[acceptance theorem] must show that valid,
supported inputs produce a compiled package. Neither a support check nor a
preservation theorem conditional on compilation proves that goal by itself.
For the retained addition example, the
{bpref "nat-add-compiled-package"}[package theorem] fixes all compiler
outputs. The {bpref "nat-add-export-instance"}[export theorem] applies to
represented inputs with the addition provider installed and room for the
sum. Starting from two mathematical naturals, the
{bpref "nat-add-executable"}[executable runner] succeeds exactly when the
three allocations fit after the reserved prefix and target fuel is positive.

The current {bpref "successful-export-property"}[] is a defined proposition,
not a proof of this public theorem. Its
{bpref "successful-export-from-admission"}[checked conditional theorem] assumes
uniform compiler admission. The {ref "public-theorem-obligations"}[proof-obligation
account] explains the entry, resources and named-call gaps that remain.

## What the existing examples establish
%%%
tag := "main-theorem-current-examples"
htmlSplit := .never
%%%

The {bpref "literal42-body-export-instance"}[fixed literal example] establishes
compilation, related entry and concrete export return. The
{bpref "uint64-identity-export-instance"}[fixed identity theorem] also proves
compilation once and relates the named source invocation to the generated
export for every UInt64 input from initialized states. The
{bpref "uint64-identity-export-from-related-runtime"}[related-runtime theorem]
covers existing related states with a clear target failure channel, given
the static compiler equations used by that theorem.

The identity's {bpref "uint64-identity-argument-shape"}[entry-domain theorem]
characterizes the admissible argument pairs exactly: one source `UInt64` scalar
and its identical `i64` word. This semantic condition matters even when two
source kinds share a Wasm carrier. The
{bpref "uint64-identity-same-carrier-not-entry"}[entry diagnostic] shows that
source return alone does not establish it.

A {bpref "named-source-entry"}[named source invocation] with no arguments
checks the cache before looking up the declaration. On a
{bpref "unified-cache-hit"}[hit] it skips the body. The
{bpref "uint64-identity-named-source-return"}[scalar identity's source path]
preserves any initial source runtime; the source/target theorem requires that
runtime to be related to the initial target store. The
{bpref "literal42-named-cache-publication"}[nullary literal] publishes its
result in that cache. Publishing a {bpref "unified-cached-option"}[boxed
Option] also changes the heap visible in the observation.

## The LCNF boundary
%%%
tag := "main-theorem-lcnf-boundary"
htmlSplit := .never
%%%

:::definition "lcnf_phase_program" (lean := "Fir.LeanIR.Program") (autoDeps := false)
A phase program is a record containing a finite array of declarations indexed
by Lean's base, mono or impure LCNF phase. The declarations use that phase's
purity index. Base and mono share a pure syntax index; the phase parameter
keeps their program types distinct. The record itself carries no well-formedness
or compiler-admissibility proof.
:::

:::definition "lcnf-phase-well-formedness" (uses := "lcnf_phase_program") (lean := "Fir.LeanIR.WellFormedAt") (autoDeps := false)
For a program at a fixed phase, `WellFormedAt` has one constructor per phase.
Base and mono require pairwise distinct declaration names. Impure requires
those distinct names and `Program.ImpureHygienic`: every declaration passes
the impure structural hygiene check. These are deliberately small structural
invariants, not ownership, primitive correctness or compiler admissibility.
:::

This paper's executable machine concerns the final impure phase;
earlier-phase semantics, including `toMono` and `toImpure`, require additional
interfaces. A {name Fir.LeanIR.CheckedProgram}`CheckedProgram` packages the
{bpref "lcnf_phase_program"}[program] and its
{bpref "lcnf-phase-well-formedness"}[phase well-formedness proof].

:::definition "lcnf_program_strata" (uses := "lcnf_phase_program") (autoDeps := false)
Four domains must be distinguished: raw syntax; a phase program; a
compiler-admissible program satisfying the theorem's static and semantic
premises; and a compiler-produced checkpoint from a named pipeline boundary.
A raw malformed program can reveal a contract gap without establishing a
compiler bug. A captured checkpoint identifies an input to the proof, while
admissibility still requires evidence for every invariant the proof uses.
:::

This development version uses Lean 4.35.0 and the native Blueprint pipeline.
Its generated source pages identify the documentation checkout; a local build
does not by itself establish main integration or deployment. The earlier
research draft described Lean 4.32.0. Its machine account is retained alongside
the current runtime, which includes Arrays and updated boxing behavior. Syntax,
pass order and runtime laws are versioned inputs; the
{ref "source-disposition-inventory"}[supporting evidence] identifies the port.

# A call that must return to its caller
%%%
tag := "retained-motivation"
%%%

Our example is an initializer in a captured Lean program. It takes no arguments,
creates an Array with capacity five, pushes tagged zero into it, and returns
the resulting singleton. Its caller is paused at a let binding: it needs the
Array in order to bind the destination variable and continue. During the call,
the machine must remember both the caller's variables and where its execution
should resume.

The initializer is lazy. Its result is stored in a global cache, so later calls
can reuse it. We consider a cold cache, where the result is absent and the body
runs. Returning from that body is only part of the operation. The runtime must
also publish the Array in the cache and mark its owned heap graph persistent,
protecting those cells from ordinary reuse, before it resumes the source caller.

Publication creates the main proof problem. The suspended caller may hold a
reuse token for an older heap cell, together with facts that allow it to reuse
that cell later. Those facts require the cell to remain ordinary, or
nonpersistent. The initializer must therefore return an Array whose publication
preserves them. We will prove this by separating the freshly constructed graph
from the caller's tracked cells. The local theorem applies to any supported
caller satisfying its assumptions; correctness of the selected compression
export, including whether it reaches this block, is a further question.
