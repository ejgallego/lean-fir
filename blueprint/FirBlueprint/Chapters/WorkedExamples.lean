import Verso
import VersoManual
import VersoBlueprint
import FirBlueprint.Notation
import FirBlueprint.Chapters.W6
import FirBlueprint.RetainedInitializerScene
import FirBlueprint.Targets.Literal42
import FirBlueprint.Targets.Literal42NamedEntry
import FirBlueprint.Targets.UInt64Identity
import FirBlueprint.Targets.NatAddCapture
import FirBlueprint.Targets.NatFragmentExample
import FirBlueprint.Targets.NatFragmentCarry
import FirBlueprint.Targets.NatFragmentForward
import FirBlueprint.Targets.NatFragmentShadow
import FirBlueprint.Targets.NatFragmentProviderExamples
import FirBlueprint.Targets.NatFragmentConstantRun
import FirBlueprint.Targets.NatFragmentDoubleEntry
import FirBlueprint.Targets.NatFragmentPressureEntry
import FirBlueprint.Targets.NatFragmentMultiStep
import FirBlueprint.Targets.CoreFragmentUniversal
import FirTalos.Correctness.FunctionExamples
import FirTalos.Correctness.FunctionCaseExample

open Verso.Genre Verso.Genre.Manual Informal
open Verso.Genre.Manual.InlineLean


#doc (Manual) "Worked correctness theorems" =>
%%%
tag := "worked-examples"
%%%

We first follow a natural-number literal from source entry through generated
Wasm to its returned value. The fixed literal theorem establishes compilation,
entry and execution for the entire concrete export. Its source execution starts
directly at the code body. The captured `UInt64` identity has a
{bpref "uint64-identity-export-instance"}[fixed export theorem] for all scalar
inputs. We then distinguish the closed
symbolic host examples and the retained initializer's local heap-and-caller
argument. The actual binary Nat-add capture below has checked structure and
complete all-input source execution. It also has
{bpref "nat-add-compiler-preservation"}[preservation by the actual generated
export], conditional on source success. Source-heap preservation has a separate
freshness condition. The encoded-sum application corollary follows later by
composing preservation with the available source result. The
{bpref "nat-fragment-multistep-membership"}[four-let example] checks the
fragment hypotheses for a body with shared intermediate values.
The Core fragment examples apply their universal preservation theorem to a
{bpref "core-fragment-option-pair-preservation"}[case with a local call] and
{bpref "core-fragment-recursive-length-preservation"}[recursive list length].

# A literal from source entry to a Wasm result
%%%
tag := "concrete-literal-walkthrough"
%%%

Consider this readable rendering of an impure LCNF body:

```
let x := 42
return x
```

Here 42 is a natural-number literal in the object-valued lane, not a `UInt64`
scalar. The theorem
{bpref "natural-literal-export-family"}[`correctNaturalLiteralReturn`]
covers a family of such bodies for arbitrary natural literals. We follow its
specialization to 42. The walkthrough first follows that theorem's supplied
compilation and entry premises. The fixed proof below then discharges those
premises for the existing hand-authored fixture. Capture from
an original Lean function remains a separate claim.

## What is given at entry?

Fix a source program containing this body, a compilation context and the
resulting Wasm module with its chosen export. The
{bpref "supported-export-package"}[supported-export package] records successful
production lowering, adaptation and concrete host resolution, the selected
source and target functions, their body correspondence and the export lookup.
The literal binding must have value `.lit (.nat 42)`; `letValueKind` must select
`.tobject`, and `getLocal` must compile a read of `x` at that same kind. These
are static equations about the supplied declaration and context.

The dynamic entry data are a source runtime $`r_0` and environment $`E_0`, a
concrete Wasm store $`S_0`, encoded `parameters` and a refinement witness.
The theorem requires:

* {bpref "concrete-state-relation"}[`StateRelated`] between these source data and
  the target store and locals initialized from the reversed parameter list.
  It relates values, heap, cached globals, world and trace, and requires a clear
  target failure channel.
* The parameter list has the selected target function's parameter count.
* `allocateNatural` succeeds for 42 in the initial concrete heap.
* The checked local write succeeds at every slot identified for `x` by the
  compiler binding lookup.

These are this theorem's entry conditions. The separate uniform argument uses
{bpref "lcnf-entry-condition"}[its own general entry condition]. Here no
current-step admission law or future target execution is supplied. The target
call receives `parameters ++ callerTail`. For the displayed result below, take
that residual caller stack to be empty; the theorem also allows an arbitrary
preserved `callerTail`.

The static package identifies the source body and generated function being
compared. The dynamic relation says that their starting values and runtime
agree. Parameter count alone establishes neither value representation nor heap
agreement. Conversely, a related starting state does not assert that either
execution will return. The family theorem proves that return; the fixed literal
proof below also constructs its package and related entry.

## Run the source body

The source begins at
{name FirTalos.Correctness.sourceCodeState}`sourceCodeState context r₀ E₀ code`,
with this body as control and empty join and frame stacks. This is the
{ref "w6-notation"}[code-body entry] used by the theorem, not the
{bpref "named-source-entry"}[named source invocation] that stages a call and
may consult a nullary cache.

The literal evaluator produces `.object (.tagged 42)` without changing $`r_0`.
The let rule binds this value to `x`; the return rule reads it and changes
control to the yielded value. With no pending frame, the next inspection
observes that return. Thus the theorem proves
{bpref "executable_evaluation"}[finite executable evaluation] to this returned
value with the original heap, globals, world and trace. The source external
implementation is arbitrary because this body makes no external request.

## Follow the generated Wasm

The proof derives the import index $`c` and local slot $`i` from the compiler
and adapter. By
{name FirTalos.Concrete.CodeAdapted.naturalLiteralReturn_eq}`naturalLiteralReturn_eq`,
the adapted compiler core is:

```
call c
local.set i
local.get i
return
```

The supported package also records the validation-only terminal suffix in the
physical function body; the explicit return above finishes before that suffix.
The resolved import at $`c` implements the natural-literal operation for 42.
Although its helper is called `allocateNatural`, 42 fits both the source tagged
range and the wasm32 immediate range: the concrete heap is unchanged and the
object word is $`2\cdot42+1=85`. This word is an immediate encoding, not a
symbolic-host handle or the unencoded number 42.

The host call pushes `.i32 85`. The checked `local.set` saves it at $`i`;
`local.get` reads that same word and the return finishes the function. The
operation refinement supplies a witness relating the resulting store and word
to the source runtime and tagged value. The proof composes this step and return
into a declaration result, then uses the package's actual export lookup to
obtain {bpref "concrete-export-termination"}[named Talos export termination].
Call numbering, local numbering, host-contract selection and this composition
are derived inside the proof.

## What has been proved?

Under the stated premises, the source body returns tagged 42 and the named
concrete export terminates with
{bpref "return-post"}[`RefinedReturnPost r₀ (.object (.tagged 42)) .tobject []`].
That postcondition supplies a final witness and physical result, relates the
complete runtime, clears the failure channel and requires a singleton result
list. The proof constructs `.i32 85` as its physical result; the public theorem
states the refined postcondition rather than a separate equality to that word.

This is a complete conditional body-to-export argument for this small family.
For the fixed body-entry example, concrete host resolution, the static package,
related empty entry, selected local layout and arity, literal/local equations,
immediate allocation and checked write are now established. Applying the
conditional family proves source evaluation and named-export termination.
Here “named export” selects a Wasm function by its export name. Starting the
source by name instead of at its body adds source-machine steps, whose cache
effect is examined below.

## Proof of the fixed literal program

The family theorem already proves the execution argument. The following fixed
instance discharges its premises for the existing hand-authored literal fixture.
This is a body-entry theorem for that fixture, rather than a new capture from
an original Lean function.

:::theorem "natural-literal-export-family" (parent := "execution") (owner := "w6") (uses := "supported-export-package, concrete-state-relation, executable_evaluation, return-post, concrete-export-termination") (lean := "FirTalos.Concrete.ConcreteSupportedExport.correctNaturalLiteralReturn") (autoDeps := false)
Fix a natural number $`n`, declaration $`d` and a supported export for
`let d; return d.fvarId`. Require `d.value = .lit (.nat n)`, successful
`.tobject` classification of the let value, and `getLocal` compiling the same
identifier to `.localGet` at `.tobject`. Fix a source runtime/environment,
concrete initial store and witness, parameters and caller tail. Assume:

* `StateRelated` holds at the target locals initialized from `parameters.reverse`;
* the parameter count equals the selected function's parameter count;
* `allocateNatural` in the initial concrete heap succeeds, producing heap $`h`
  and word $`z`;
* for every slot selected for `d.fvarId` by the compiler binding lookup, writing
  the Wasm `i32` conversion of $`z` to that slot succeeds.

For any source external implementation, the source `sourceCodeState` executes
to the runtime/value pair computed by `literal` at `.nat n`. The actual named
export terminates from the initial store and `parameters ++ callerTail` with
`RefinedReturnPost` for that source runtime/value, `.tobject` and the unchanged
caller tail. Source evaluation and target execution are conclusions.
:::

:::theorem "literal42-body-export-instance" (parent := "execution") (owner := "w6") (uses := "lcnf_phase_program, executable_evaluation, return-post, concrete-export-termination") (tags := "program-instance, retain-control") (lean := "FirBlueprint.Targets.literal42ConcreteBodyExport") (autoDeps := false)
Fix the existing hand-authored
{name Fir.Wasm.abiLiteralProgram}`abiLiteralProgram`, its
{name FirTalos.Correctness.abiLiteralCode}`abiLiteralCode`, and the existing
`abiLiteralSourceModule` and `abiLiteralAdaptedModule`. Prove that production
`lowerSupported` and adaptation succeed with exactly those module outputs.
There exists a concrete resolved-host package such that `resolveHosts` of
that source module succeeds with that package and, for every source external
implementation, both of the following hold:

* `sourceCodeState abiLiteralContext {} [] abiLiteralCode` executes to the
  returned observation of `.object (.tagged 42)` with the same empty runtime;
* the adapted module's named concrete `main` export, using those resolved
  hosts, terminates from `initialStore abiLiteralSourceModule
  abiLiteralAdaptedModule.wasmModule`, with no arguments, satisfying
  `RefinedReturnPost {} (.object (.tagged 42)) .tobject []`.

The host package is chosen before the external implementation and execution.
The supported package, related entry, arity, literal/local equations and checked
write are to be established for these fixed data, not retained as assumptions.

:::

:::proof "literal42-body-export-instance" (uses := "natural-literal-export-family, literal42-concrete-host-resolution, literal42-concrete-empty-entry, literal42-selected-execution-facts, literal42-immediate-allocation")
Reuse the exact lowering and adaptation equations, and choose the
{bpref "literal42-concrete-host-resolution"}[concrete resolved hosts] before
the arbitrary source external implementation. The proof then uses one
production-selected package throughout:

* Obtain its context, source function, retained cache/declaration identities
  and full `StateRelated` entry from
  {bpref "literal42-concrete-empty-entry"}[the checked package/entry composition].
  The relation uses the actual initial store, module witness and
  `spec.targetFunction.toLocals []`.
* Apply {bpref "literal42-concrete-selected-layout"}[the universal layout theorem]
  to that same package. Its singleton `.tobject` binding, empty target parameter
  list and single `i32` local give the
  {bpref "literal42-selected-execution-facts"}[actual local lookup, zero arity and checked write]
  at slot zero. No separately chosen function row or existential is substituted.
* The literal declaration has value `.nat 42` and kind `.tobject`.
  {bpref "literal42-immediate-allocation"}[Immediate allocation] preserves the
  heap and produces word 85. Source literal evaluation likewise preserves the
  empty runtime and returns `.object (.tagged 42)`.
* Instantiate the {bpref "natural-literal-export-family"}[conditional family]
  with those facts, the same package/entry and empty parameter and caller-tail
  lists. The package's `contextProgram` equation identifies its source state
  with `sourceCodeState abiLiteralContext {} [] abiLiteralCode`; full context
  equality is unnecessary. This yields both source evaluation and the fixed
  named-export postcondition.

Thus the fixed body-entry theorem has no package, entry, allocation or write
premise. Its compiled proof retains the reused native-decision and bitvector
assumptions recorded with the checkpoint. This does not assert source capture,
named source invocation or correctness of an emitted binary artifact.
:::

Every row below is discharged for these fixed data.

:::table +header
*
  * Required fact
  * Evidence now
  * Discharge
*
  * Lowering and adaptation
  * Existing checked fixture lemmas
  * Reuse the literal source-module and adapted-module equations; these do not depend on the host model.
*
  * Concrete supported package
  * {bpref "literal42-concrete-package"}[Checked concrete construction]
  * Reuse the actual production package, retaining its context, source function, cache policy and selected declaration. Concrete resolution is checked separately.
*
  * Literal kind and local read
  * {bpref "literal42-selected-execution-facts"}[Checked selected lookup]
  * The exact `.tobject` row gives `getLocal` and compiler binding index zero; the fixed declaration's compiled kind gives `.tobject`.
*
  * Related empty entry
  * {bpref "literal42-concrete-empty-entry"}[Checked package and entry composition]
  * Retain the package's actual source function and selected target locals with the full concrete initial-state relation.
*
  * No parameters and a writable result slot
  * {bpref "literal42-concrete-selected-layout"}[Checked layout] and {bpref "literal42-selected-execution-facts"}[write]
  * Empty target parameters and the single `i32` local give zero arity and a successful checked write of word 85 at slot zero.
*
  * Literal success and encoding
  * {bpref "literal42-immediate-allocation"}[Checked immediate allocation]
  * Source literal reduction preserves the runtime; concrete allocation preserves any heap and produces encoded word 85.
*
  * Source and named export execution
  * {bpref "literal42-body-export-instance"}[Checked fixed application]
  * Apply the family after the preceding facts and transport the source state through the common program. No uniform admission law or general resource premise is required for this immediate literal.
:::

For the first row, the checked equations are
{name FirTalos.Correctness.abiLiteralSourceModule_lowered}`abiLiteralSourceModule_lowered`
and {name FirTalos.Correctness.abiLiteralAdaptedModule_adapted}`abiLiteralAdaptedModule_adapted`.
The symbolic host-resolution and export packages cannot replace the concrete
ones. The checked {bpref "literal42-concrete-package"}[concrete construction]
uses the existing {bpref "supported-export"}[pipeline constructor] and retains
the actual generated context and function, cache policy and declaration.
The {bpref "literal42-concrete-selected-layout"}[layout theorem] applies to
that package itself. `getLocal`, target-local initialization and the checked
write therefore use the retained row. `sourceCodeState`
reads only the context's program; the constructor's `contextProgram` equation
therefore connects its source state to the fixed one without identifying every
context field.

For entry, {name Fir.Wasm.Concrete.ConcreteRuntimeRel.moduleInitial}`moduleInitial`
already relates the empty source runtime to initial concrete memory, declared
globals and the module's closure tables. The checked
{bpref "literal42-selected-empty-entry"}[entry lemma] lifts that result through concrete
{name FirTalos.Concrete.initialStore}`initialStore` and its host, adding the
clear failure channel and vacuous empty-environment relation for the selected
function's actual locals. That conditional lemma is now composed with the
actual package in {bpref "literal42-concrete-empty-entry"}[the fixed entry fact].
The family accepts genuinely related arbitrary entries; this fixed proof
constructs its entry rather than asking the caller to supply one.

:::theorem "literal42-selected-empty-entry" (parent := "execution") (owner := "w6") (uses := "supported-export-package, concrete-state-relation") (lean := "FirBlueprint.Targets.literal42SelectedConcreteEntry") (autoDeps := false)
Given a concrete supported-export package for the fixed `abiLiteralProgram`,
`abiLiteralCode`, `abiLiteralSourceModule`, `abiLiteralAdaptedModule` and export
`main`, the empty source runtime and environment are `StateRelated` to the
actual concrete initial store, the selected target function's
`spec.targetFunction.toLocals []` and the module's initial refinement witness.
The witness uses that source module's closure dispatch and descriptors.

The proof derives runtime initialization, the clear failure channel and the
vacuous empty-environment local relation. The static package is its sole
premise; {bpref "literal42-concrete-package"}[the concrete fixture construction]
now supplies one. Zero arity, literal/local equations, allocation success and
the checked write are established separately before applying the family in
{bpref "literal42-body-export-instance"}[the fixed instance].
:::

:::theorem "literal42-concrete-host-resolution" (parent := "compiler") (owner := "w6") (lean := "FirTalos.Concrete.literal42ConcreteHosts_resolved") (autoDeps := false)
Production concrete `resolveHosts abiLiteralSourceModule` succeeds with
`literal42ConcreteHosts`. These are the concrete linear-memory hosts, not the
older symbolic handle-table package. This is a resolution equation; it does
not itself construct a supported export or establish execution. The proof uses
a fixed native-decision check.
:::

:::theorem "literal42-concrete-package" (parent := "compiler") (owner := "w6") (uses := "supported-export-package") (lean := "FirTalos.Concrete.literal42ConcreteSupportedExport") (autoDeps := false)
There exist a production-selected context, source function and concrete
supported-export package for `abiLiteralProgram`, `abiLiteralCode`, the fixed
source/adapted modules, `literal42ConcreteHosts` and export `main`.
The result retains the exact generated cache policy and identifies its source
declaration as `literal42SourceDeclaration`. No caller-supplied context,
handwritten function row, dynamic state relation or execution is assumed.

The fixed checks use `native_decide`; their exact compiled assumptions are
recorded with the proof checkpoint.
:::

:::proof "literal42-concrete-package" (uses := "literal42-concrete-host-resolution, supported-export")
Reuse the checked lowering/adaptation equations and concrete resolution,
establish closure flow and the fixed declaration/body/result facts, then apply
the production supported-export constructor. The retained context and function
come from that constructor. The
{bpref "literal42-concrete-selected-layout"}[layout theorem] supplies their
concrete row and zero arity for the execution argument.
:::

:::theorem "literal42-concrete-empty-entry" (parent := "execution") (owner := "w6") (uses := "supported-export-package, concrete-state-relation") (lean := "FirBlueprint.Targets.literal42ConcreteEmptyEntry") (autoDeps := false)
There exist a selected context, source function and concrete supported
package, together with its cache-policy and source-declaration identities and
the full `StateRelated` entry from the empty source runtime/environment to the
actual concrete initial store, `spec.targetFunction.toLocals []` and the module's
initial witness. The concrete hosts are `literal42ConcreteHosts`.
There is no package-existence or dynamic-entry premise.

This composes checked package construction with the conditional entry theorem;
it inherits the package's native-decision assumptions. The separate
{bpref "literal42-concrete-selected-layout"}[layout theorem] and
{bpref "literal42-selected-execution-facts"}[execution facts] apply directly
to this same package witness. Allocation and the final family application
complete {bpref "literal42-body-export-instance"}[the body-entry proof].
:::

:::proof "literal42-concrete-empty-entry" (uses := "literal42-concrete-package, literal42-selected-empty-entry")
Obtain the actual package and its retained identities, then apply the selected
empty-entry theorem to that same package. Keep the resulting context and
function with the relation for the remaining execution proof.
:::

:::theorem "literal42-concrete-selected-layout" (parent := "compiler") (owner := "w6") (uses := "supported-export-package") (lean := "FirTalos.Concrete.literal42ConcreteSelectedLayout") (autoDeps := false)
For any concrete supported-export package for the fixed literal program,
modules, `literal42ConcreteHosts` and export `main`, its own context has exactly
the local-kind row `[(abiLiteralDecl.fvarId, .tobject)]`. Its selected target
function has no parameters and exactly one `i32` local. These equations apply
to the same package already held by the proof; no replacement witness is chosen.
The proof identifies the selected functions through their checked lookups and
then computes these fixed forms.
:::

:::theorem "literal42-selected-execution-facts" (parent := "execution") (owner := "w6") (uses := "supported-export-package") (lean := "FirBlueprint.Targets.literal42SelectedExecutionFacts") (autoDeps := false)
For any concrete supported-export package for `abiLiteralProgram`,
`abiLiteralCode`, `abiLiteralSourceModule`, `abiLiteralAdaptedModule`,
`literal42ConcreteHosts` and export `main`, `getLocal` compiles `abiLiteralDecl.fvarId`
to `.localGet` at `.tobject`, and `findFVar?` in the selected source function's
bindings returns slot zero. The selected target has zero parameters, and the
checked write of `.i32 85` at slot zero in `spec.targetFunction.toLocals []`
succeeds, producing the one-element locals `[.i32 85]`.
:::

:::proof "literal42-selected-execution-facts" (uses := "literal42-concrete-selected-layout")
Use the exact local-kind row for `getLocal` and, through `spec.localKindsExact`,
for the compiler binding lookup. Reduce parameter count and target-local
initialization using the same package's empty parameters and singleton local.
The resulting initialized slot admits the checked write.
:::

:::theorem "literal42-immediate-allocation" (parent := "execution") (owner := "w6") (lean := "FirBlueprint.Targets.literal42ImmediateAllocation") (autoDeps := false)
For every concrete heap `heap`, `allocateNatural heap 42` succeeds with the
unchanged heap and the word 85. Natural 42 takes the immediate branch: its
encoded physical word is $`2 \cdot 42 + 1 = 85`, so no heap growth or resource
premise is required for this allocation.
:::

## Named source entry and cache publication

At the source boundary for a generated code export, resolve the declaration,
bind its parameters exactly, and enter its body without an internal
declaration-cache frame. The differential oracle uses this
{bpref "source-export-entry-adapter"}[source-export adapter], matching the
{bpref "literal42-body-export-instance"}[proved body-entry fixture]. The export
name selects the body to enter; it does not add the source machine's named-call
administration.

Starting instead with {bpref "named-source-entry"}[`initialState`]
invokes the source declaration by name. For the fixed nullary literal fixture,
the {bpref "literal42-named-cache-publication"}[four-step calculation] shows
that its cache frame publishes `main` with tagged 42. The actual terminal
runtime therefore has a nonempty global table. This literal body has no nullary
call site, so {name Fir.Wasm.cachedDeclarationNames}`cachedDeclarationNames`
is empty; its direct target export has no corresponding `main` publication.

The distinction matters to the full runtime contract. A target final store
satisfying the body theorem's `RefinedReturnPost {}` cannot also relate to that
published source runtime, even using another witness:
{bpref "literal42-named-runtime-incompatibility"}[the cache requirements conflict].
The {bpref "literal42-named-observation-diagnostic"}[separate observation calculation]
shows equal returned observations for this fixture because that projection
omits globals. The {bpref "concrete-runtime-relation"}[full runtime relation]
still distinguishes those states. This named-call comparison leaves the
already proved code-export contract unchanged.

:::definition "source-export-entry-adapter" (parent := "contracts") (owner := "w6") (uses := "source-fuel-runner, named-source-entry") (autoDeps := false)
The differential source adapter first looks up the named declaration and
binds the supplied arguments to its parameters exactly. Missing declarations
and binding failures produce source fault observations. For a code declaration,
it runs the selected body at `.code` with that bound environment, empty joins
and frames, and the default empty runtime. It adds no internal nullary cache
frame. An external declaration instead delegates to named `runProgram`.

This is the existing private `runSourceExport` helper called by
`runDifferential` in `integration/talos/FirTalos/Differential.lean`. The
enclosing differential runner rejects heap-backed entry arguments and live
reuse tokens because this boundary supplies no initial heap. The code-export
theorem covers the code-body branch, not the external-declaration fallback.
Exact body entry and parameter binding still require the target's ABI and
runtime refinement premises.
:::

:::theorem "literal42-named-cache-publication" (parent := "execution") (owner := "w6") (uses := "named-source-entry, executable_evaluation") (tags := "program-instance, retain-control") (lean := "FirBlueprint.Targets.literal42NamedEntrySteps, FirBlueprint.Targets.literal42NamedCachePublished") (autoDeps := false)
For every source external implementation, `initialState abiLiteralProgram main #[]`
reaches `literal42NamedFinalState` in exactly four successful executable steps.
Its `literal42NamedPublishedRuntime` has globals
`[(main, .object (.tagged 42))]` and differs from the empty runtime. The final
control is yielded tagged 42 with no remaining frames. The terminal observation
inspection is not counted among those four steps.
:::

:::proof "literal42-named-cache-publication" (uses := "nullary_cache_semantics")
The cold named invocation enters the code with `.cache main`; the next two
steps bind the literal and return its value. The fourth step fires the cache
frame, calling `setGlobal` and leaving the yielded value with an empty frame
stack. The immediate value leaves the heap unchanged.
:::

:::theorem "literal42-named-runtime-incompatibility" (parent := "execution") (owner := "w6") (uses := "return-post, concrete-runtime-relation") (tags := "program-instance, retain-control") (lean := "FirBlueprint.Targets.literal42BodyPost_excludesNamedRuntime") (autoDeps := false)
If a target final store and result list satisfy
`RefinedReturnPost {} (.object (.tagged 42)) .tobject []`, then no refinement
witness relates that final store's concrete runtime to
`literal42NamedPublishedRuntime`. The claim concerns the full runtime relation,
including cached globals; it leaves the proved body/export theorem unchanged.
:::

:::proof "literal42-named-runtime-incompatibility" (uses := "literal42-named-cache-publication")
Relating the published source runtime requires an initialized concrete slot
for `main`. The body postcondition's reverse global relation would then require
`main` in the empty source globals, a contradiction. Changing the witness does
not remove these two global-table requirements.
:::

:::theorem "literal42-named-observation-diagnostic" (parent := "execution") (owner := "w6") (uses := "named-source-entry, executable_evaluation, machine_observation_projection") (tags := "program-instance, retain-control") (lean := "FirBlueprint.Targets.literal42NamedEntryObservation") (autoDeps := false)
For every source external implementation, the named literal invocation
evaluates to `ReturnedObservation literal42NamedPublishedRuntime`
of tagged 42. That observation equals `ReturnedObservation {}` of the same
value. This separately named diagnostic uses the existing projection, which
omits cached globals. It proves no full-runtime refinement or cache-erasure law.
:::

:::proof "literal42-named-observation-diagnostic" (uses := "literal42-named-cache-publication")
Use the four-step path and the final yielded-state inspection. The published
and empty runtimes have the same heap, world and trace, so their returned
observations coincide even though their global tables differ.
:::

## A captured UInt64 identity

Let $`x` be a 64-bit unsigned integer, so $`0 \le x < 2^{64}`. An identity
function returns this argument unchanged. Write $`v_x` for the source scalar
`.scalar (.uint64 x)` and $`q_x` for the Wasm word `.i64 x`. This input pair
contains no heap reference. The question is whether the export for the fixed
captured identity returns that same scalar for every $`x`.

The capture is taken from {name Fir.Validation.Corpus.Source.idUInt64}`Source.idUInt64`. It fixes a
final impure LCNF input to the backend proof. Relating the original Lean
function's execution to that captured program through earlier compiler passes
remains a separate semantic argument.

:::proposition "uint64-identity-fixture" (parent := "compiler") (owner := "w6") (uses := "lcnf_phase_program") (lean := "FirBlueprint.Targets.uint64IdentityCaptureShape") (autoDeps := false)
Write $`p` for {name FirBlueprint.Targets.uint64IdentityProgram}`uint64IdentityProgram`, $`d` for
{name FirBlueprint.Targets.uint64IdentityDeclaration}`uint64IdentityDeclaration` and $`a` for
{name FirBlueprint.Targets.uint64IdentityParameter}`uint64IdentityParameter`.
The captured declaration is named `Fir.Validation.Corpus.Source.idUInt64`;
$`p` has one declaration; $`d` has the single parameter $`a`; that parameter
has impure LCNF type `UInt64`; and its body returns `a.fvarId`.
These are structural facts about the stored capture.
:::

For input $`x`, let $`E_x` bind that captured parameter to $`v_x` in the empty
environment. Let $`\sigma_x` be the state for $`p` at the captured return body,
with environment $`E_x`, empty runtime, and empty joins and frames. This is the
{bpref "source-export-entry-adapter"}[code-export boundary].

Use the {bpref "physical-argument-row"}[argument relation] to compare source
and physical values position by position at specified ABI kinds. Its witness
records representation metadata for heap-based values; the scalar case below
does not depend on that metadata.

The chosen pair $`v_x,q_x` describes the complete argument domain of the
`uint64` entry relation. The following equivalence makes both the value shape
and the matching bit pattern explicit; there is no additional scalar range or
heap-address condition hidden in that relation.

:::theorem "uint64-identity-argument-shape" (parent := "contracts") (owner := "w6") (uses := "physical-argument-row") (lean := "FirBlueprint.Targets.uint64IdentityArgumentShape") (autoDeps := false)
For every refinement witness $`w`, physical argument list $`\vec q` and source
argument list $`\vec v`,

$$`
\operatorname{ArgsRel}_w([\mathsf{uint64}],\vec q,\vec v)
\quad\Longleftrightarrow\quad
\exists x:\mathsf{UInt64},\;
\vec q=[\mathsf{i64}(x)]\quad\land\quad
\vec v=[\mathsf{scalar}(\mathsf{uint64}(x))].
`

The equivalence holds for every $`w`: these scalar arguments do not constrain
its address or descriptor maps. This statement classifies argument pairs; it
does not assert a runtime check of the source argument's type.
:::

:::proof "uint64-identity-argument-shape" (uses := "physical-value-relation")
Invert the argument-list relation. Its one ABI entry requires exactly one
physical and one source value. Inverting the physical relation at `uint64`
leaves only an `i64` word paired with the corresponding source `uint64` scalar.
Conversely, those constructors relate every such pair under any witness.
:::

### The guarantee and its remaining inputs

For this example, the {bpref "uint64-identity-export-from-related-runtime"}[checked
compiler theorem] starts with three facts about the fixed capture. These facts
must hold before we choose the input $`x`:

:::table +header
*
  * Input to the theorem
  * What remains to establish it
*
  * `declarationParameterKinds? p d = some #[.uint64]`
  * The closed {bpref "uint64-identity-parameter-classification"}[parameter-classifier equation] is open. Knowing the stored type is `UInt64` is not yet a proof that the executable classifier accepts it.
*
  * `lowerSupported p = .ok M`, for the actual symbolic output $`M`
  * The {bpref "uint64-identity-lowering-of-type-scope"}[lowering calculation] is checked given classification and the open {bpref "uint64-identity-type-scope"}[signature scope check].
*
  * `validateModule M = .ok ()`
  * {bpref "uint64-identity-symbolic-validation"}[Symbolic validation] remains open. Its plan checks the cache table, labels and operand stack of the actual module.
:::

From these facts, the theorem constructs the adapted module $`T` and proves
that the named source invocation and the concrete export return the same
argument for every $`x`. The source and target may start in any related
runtime and store with a clear target failure channel. The target uses the
empty resolved-host environment. The earlier initialized-store result is
proved as well.
The full return postcondition preserves the source runtime and exact returned
value, rather than comparing only the scalar observed at the boundary.

The rest of the example explains that argument in stages. We first follow
named source entry, then construct the compiler evidence. Finally we relate
the two entry states and compose execution in the
{bpref "uint64-identity-export-instance"}[fixed-instance theorem].

### Named entry for the scalar identity

The named invocation can also be followed directly for this capture. Unlike
the nullary literal, it supplies one argument to a declaration with one
parameter. Let $`\sigma_{x,r}` be the body state $`\sigma_x` with source runtime
$`r` in place of the empty runtime.

:::theorem "uint64-identity-named-source-return" (parent := "execution") (owner := "w6") (uses := "uint64-identity-fixture, named-source-entry, executable_evaluation, source-fuel-runner") (lean := "FirBlueprint.Targets.uint64IdentityNamedEntryStep, FirBlueprint.Targets.uint64IdentityNamedReturn") (autoDeps := false)
For every source external implementation $`\varepsilon`, source runtime $`r`
and input $`x`, `initialState p d.name #[v_x] r` takes one executable step to
$`\sigma_{x,r}`. In exactly two successful executable steps it reaches yielded
$`v_x`, with environment $`E_x`, the same full runtime $`r`, and empty joins
and frames. For every natural number $`n`,

`runProgram (n + 3) ε p d.name #[v_x] r = .done (ReturnedObservation r v_x)`.

The terminal observation inspection is separate from the two successful
steps and consumes the third fuel unit. The runtime is arbitrary, including
when its globals already contain an entry for `d.name`.
:::

:::proof "uint64-identity-named-source-return" (uses := "core_step_function")
The {bpref "named_call_arity_split"}[named-call rules] select the actual
captured declaration, and exact binding installs $`E_x`. The nonempty argument
array bypasses the {bpref "nullary_cache_semantics"}[nullary cache lookup].
There are no excess arguments to save in an apply frame; the nonnullary call
also adds no cache frame. The {bpref "return_and_unreachable"}[return rule]
reads the bound parameter and yields
$`v_x`. With empty frames, the following inspection returns the observation.
None of these operations changes the runtime or makes an external request.
:::

With the empty runtime, the first successor is precisely $`\sigma_x`. This
supplies the source named-entry connection for the scalar example. Its absence of cache
publication differs from the
{bpref "literal42-named-cache-publication"}[nullary literal calculation]. The
target export guarantee below still requires the static compiler inputs; this
source execution constructs none of them.

The source machine does not use the stored type annotation as an argument
validator. For this return-only body it can bind and return *any* single source
value. That larger source-execution domain must not be mistaken for the domain
of the compiler theorem.

:::theorem "uint64-identity-untyped-source-return" (parent := "execution") (owner := "w6") (uses := "uint64-identity-fixture, named-source-entry, executable_evaluation, source-fuel-runner") (lean := "FirBlueprint.Targets.uint64IdentityNamedReturnOfSingleArgument") (autoDeps := false)
For every source external implementation $`\varepsilon`, runtime $`r` and
semantic value $`v`, the invocation `initialState p d.name #[v] r` takes two
successful executable steps to yielded $`v`, with environment `bind [] a.fvarId v`,
unchanged runtime $`r`, and empty joins and frames. For every natural $`n`,

`runProgram (n + 3) ε p d.name #[v] r = .done (ReturnedObservation r v)`.

The third fuel unit is the terminal inspection. No scalar-shape or ABI premise
is needed for this source-only execution statement.
:::

:::proof "uint64-identity-untyped-source-return" (uses := "named_call_arity_split, return_and_unreachable")
The one argument binds to the captured parameter, then the return instruction
looks up that binding. Neither step inspects its semantic value constructor.
The nonnullary call adds no cache frame and the return changes no runtime field.
:::

:::theorem "uint64-identity-same-carrier-not-entry" (parent := "contracts") (owner := "w6") (uses := "uint64-identity-fixture, physical-argument-row, source-fuel-runner, source-value-forms") (tags := "program-instance, retain-control") (lean := "FirBlueprint.Targets.uint64IdentitySameCarrierIsNotEntry") (autoDeps := false)
For every $`\varepsilon,r,x`, the source runner on `#[.usize x]` returns
`ReturnedObservation r (.usize x)` with fuel three. Nevertheless, for every
witness $`w` and physical argument list $`\vec q`,

$$`\neg\operatorname{ArgsRel}_w([\mathsf{uint64}],\vec q,[\mathsf{usize}(x)]).`
:::

:::proof "uint64-identity-same-carrier-not-entry" (uses := "uint64-identity-untyped-source-return, uint64-identity-argument-shape")
Apply the source-return theorem to `.usize x`. The argument-shape equivalence
excludes this semantic constructor at `uint64`, independently of its bits or
the physical argument chosen. Although `usize` and `uint64` both use the `i64`
carrier, their source values are distinct.
:::

This diagnostic is not a compiler counterexample: the invocation lies outside
the declared scalar entry contract. It shows why successful source execution,
correct argument count and matching Wasm lane width do not establish that
contract. The physical argument relation supplies the missing semantic fact.

### What must the compiler supply?

The entry and body lemmas use three static inputs. A
{bpref "generated-declaration-row"}[generated declaration row] connects the
captured declaration and return body to a context
$`C`, symbolic module $`M`, symbolic function $`F` and adapted module $`T`.
A {bpref "supported-export-package"}[supported-export package] records successful
lowering, adaptation and host resolution, together with the canonical export
lookup. The {bpref "uint64-identity-parameter-classification"}[classifier equation]
below states that the compiler assigns the single parameter the `uint64` ABI
kind. This is an equation about the compiler's classification of the captured
declaration; it is not a restriction to selected values of $`x`.

The row and export package must use the same $`C,M,F,T`. Their canonical export
and function lookups then identify the same target function, so its initialized
parameter locals are the locals used by the export proof. Separate existential
proofs of some row and some export would not establish that agreement. All this
static data is fixed before the arbitrary input and source external
implementation.

From those inputs, the {bpref "uint64-identity-selected-entry"}[entry theorem]
derives the representation of $`E_x` in the actual initial store and target
locals, including arity. The
{bpref "uint64-identity-conditional-body-export"}[execution theorem] then proves
source return and target termination for every $`x`. The
{bpref "uint64-identity-generated-export-of-pipeline"}[construction below]
derives the row and export together from successful lowering, adaptation and
public result classification. The {bpref "uint64-identity-export-instance"}[fixed-program theorem]
instantiates this argument on the actual compiler output.

:::theorem "uint64-identity-parameter-classification" (parent := "frontier") (owner := "w6") (priority := "high") (uses := "uint64-identity-fixture, abi-kinds-and-carriers") (lean := "FirBlueprint.Targets.uint64IdentityParametersClassified") (autoDeps := false)
The {name Fir.Wasm.declarationParameterKinds?}`parameter classifier` for the fixed captured program and declaration returns
exactly one `uint64` ABI kind:

`Fir.Wasm.declarationParameterKinds? uint64IdentityProgram uint64IdentityDeclaration = some #[.uint64]`.
:::

:::proof "uint64-identity-parameter-classification"
The canonical scalar classifier recognizes the captured parameter type.
The sole use is the return, which cannot forward its operand to an erased
parameter. The erasure check therefore retains the scalar lane.
:::

:::theorem "uint64-identity-result-classification-from-parameters" (parent := "compiler") (owner := "w6") (tags := "conditional") (uses := "uint64-identity-fixture, abi-kinds-and-carriers") (lean := "FirBlueprint.Targets.uint64IdentityResultClassifiedOfParameters") (autoDeps := false)
For the captured identity, assume
`declarationParameterKinds? p d = some #[.uint64]`.
Then its public result classifier returns that same scalar kind:

`abiKind? d.type = .ok (some .uint64)`.
:::

:::proof "uint64-identity-result-classification-from-parameters"
The captured result and parameter annotations have the same type,
$`\tau_d = \tau_a`; Lean checks this equality by reduction of the capture.
The declaration has one parameter. Its parameter-classifier result can be
`uint64` only when the public classifier returns `some .uint64`: a failed
classification produces no parameter row, and either a void result or an
erasure refinement produces the erased lane. Inspecting these branches gives
public classification of $`\tau_a`, and the type equality gives the result
for $`\tau_d`.

This proof uses the parameter-classifier equation as a hypothesis. It does not
evaluate the opaque expression comparison or prove that hypothesis for the
capture. It shows that public result classification is not an independent
remaining obligation for this identity.
:::

:::theorem "uint64-identity-closure-flow" (parent := "frontier") (owner := "w6") (uses := "uint64-identity-fixture") (lean := "FirBlueprint.Targets.uint64IdentityClosureFlow") (autoDeps := false)
The fixed captured program passes the production
{name Fir.Wasm.closureFlowSafeProgram}`closure-flow check`:

`Fir.Wasm.closureFlowSafeProgram uint64IdentityProgram = true`.
:::

:::proof "uint64-identity-closure-flow"
Kernel reduction identifies the actual captured declaration array as `#[d]`.
The captured body's equation identifies its code as `.return a.fvarId`.
Apply the production
{name Fir.Wasm.closureFlowSafeProgram_singleton_code}`singleton-program equation`
to reduce the program check to this code with empty shape information. The
{name Fir.Wasm.closureFlowSafeCode_return}`return equation` then proves `true`.

The resulting equation supplies a separate static input to the
{bpref "supported-export"}[supported-export constructor]. The identity's
{bpref "uint64-identity-parameter-classification"}[parameter-classifier equation]
remains open and is independent of this checked fact.
:::

The identity returns an existing parameter, so its symbolic body needs no
runtime helper. The generic
{bpref "singleton-return-imports-and-hosts"}[return-only result] therefore derives
its actual empty import table from successful lowering. The resolver still
checks symbolic validation; successful adaptation supplies that guard.

:::theorem "uint64-identity-package-of-pipeline" (parent := "compiler") (owner := "w6") (tags := "conditional") (uses := "uint64-identity-fixture, supported-export-package, abi-kinds-and-carriers") (lean := "FirBlueprint.Targets.uint64IdentitySupportedExportOfPipeline") (autoDeps := false)
Fix a symbolic module $`M`, adapted module $`T` and ABI kind $`\kappa`. Assume
`lowerSupported p = .ok M`, `adapt M = .ok T` and successful
{name Fir.Wasm.abiKind?}`public result classification`,
`abiKind? d.type = .ok (some κ)`.

Then `M.imports = #[]` and `resolveHosts M = .ok { hosts := [] }`. There exist
a context $`C`, symbolic function $`F` and concrete supported-export package `spec`
for the captured return body, those same modules, the empty host table and
canonical export name `d.name.toString`. The context retains
`C.cachedDeclarations = cachedDeclarationNames p`, and the package's retained
source declaration is $`d`.

The constructor retains its selected effective result ABI; the conclusion does
not identify `spec.sourceResultKind` with $`\kappa`.
:::

:::proof "uint64-identity-package-of-pipeline" (uses := "singleton-return-imports-and-hosts, uint64-identity-closure-flow, supported-export")
Use the actual capture's singleton declaration array and return-body equation.
The generic return-only result gives empty imports and exact empty host
resolution; {name FirTalos.Correctness.adapt_source_valid}`adapt_source_valid`
supplies its validation guard. Use the checked closure-flow equation, actual
declaration lookup, body and result-classification input in the production
supported-export constructor, retaining the same module outputs and resolved
hosts throughout.
:::

The export package provides the module-wide facts needed for execution. We
also need the parameter layout used by its particular function. The next
construction keeps these pieces together, so the entry proof cannot accidentally
use locals belonging to a different function.

:::theorem "uint64-identity-generated-export-of-pipeline" (parent := "compiler") (owner := "w6") (tags := "conditional") (uses := "uint64-identity-fixture, generated-declaration-row, supported-export-package, abi-kinds-and-carriers") (lean := "FirBlueprint.Targets.uint64IdentityGeneratedExportOfPipeline") (autoDeps := false)
Fix $`M`, $`T` and an ABI kind $`\kappa`. Assume `lowerSupported p = .ok M`,
`adapt M = .ok T` and `abiKind? d.type = .ok (some κ)`.

There exist a context $`C` and symbolic function $`F`, a generated internal-declaration
row for $`p,d,C` and the captured return body in $`M,F,T`, and a
supported-export package for that same body and those same indices. Its hosts
are the empty table and its export name is `d.name.toString`. Moreover,
`C.cachedDeclarations = cachedDeclarationNames p`, and the export package's
retained source declaration is $`d`.
:::

:::proof "uint64-identity-generated-export-of-pipeline" (uses := "uint64-identity-package-of-pipeline")
The conditional package theorem supplies module-wide support and alignment
facts for $`M,T` and the empty hosts. Its retained declaration identifies the
actual lookup of $`d`. Apply
{name FirTalos.Concrete.ConcreteGeneratedInternalDeclaration.exists_ofSupportedPipeline}`the production row selector`
to this declaration and its captured body. For the resulting row, use
{name FirTalos.Concrete.ConcreteGeneratedInternalDeclaration.toSupportedFunction}`toSupportedFunction`
to combine its function-specific equations with those module-wide facts, then
{name FirTalos.Concrete.ConcreteGeneratedInternalDeclaration.canonicalExport}`canonicalExport`
to supply the export lookup. The export has the row's context and function by
construction; no equality of independently chosen contexts is assumed.
:::

### Checking the source and calculating lowering

Before calculating lowering, we must also justify the source signature's
scope check. This is easy mathematically for a closed scalar type, but its
production checker has a constant-expression equation.

:::theorem "uint64-identity-type-scope" (parent := "frontier") (owner := "w6") (priority := "high") (uses := "uint64-identity-fixture, lcnf-hygiene-check") (lean := "FirBlueprint.Targets.uint64IdentityTypeScope") (autoDeps := false)
The captured parameter type passes the expression-scope check beneath the
single parameter identifier:

`Fir.LeanIR.ImpureHygiene.exprScoped [a.fvarId] a.type = true`.
:::

:::proof "uint64-identity-type-scope"
The parameter type is constant. The production constant-expression equation
proves the scope check in the single-parameter scope.
:::

:::theorem "uint64-identity-support-of-type-scope" (parent := "compiler") (owner := "w6") (tags := "conditional") (uses := "uint64-identity-fixture, lcnf-hygiene-check, wasm-support-check") (lean := "FirBlueprint.Targets.uint64IdentitySupportedOfTypeScope") (autoDeps := false)
Assume `declarationParameterKinds? p d = some #[.uint64]` and
`exprScoped [a.fvarId] a.type = true`. Then `WasmSupported p` holds.
:::

:::proof "uint64-identity-support-of-type-scope" (uses := "uint64-identity-result-classification-from-parameters, uint64-identity-closure-flow")
Parameter classification gives the public scalar kind and excludes an erased
parameter lane. The parameter and result have the same type, so the supplied
scope check covers both annotations. The captured return body and unique
parameter then pass the remaining hygiene, declaration-support and
reuse-capacity checks. Combine these with the checked closure-flow equation.
:::

:::theorem "uint64-identity-lowering-of-type-scope" (parent := "compiler") (owner := "w6") (tags := "conditional") (uses := "uint64-identity-fixture, lcnf-hygiene-check, compiler-cache-name-table") (lean := "FirBlueprint.Targets.uint64IdentityLoweringOfTypeScope") (autoDeps := false)
Assume `declarationParameterKinds? p d = some #[.uint64]` and
`exprScoped [a.fvarId] a.type = true`. There is a symbolic module $`M` with
`lowerSupported p = .ok M` and
`M.initializers = cachedDeclarationNames p`.
:::

:::proof "uint64-identity-lowering-of-type-scope" (uses := "uint64-identity-support-of-type-scope, uint64-identity-result-classification-from-parameters")
The support result supplies successful source validation. Production parameter
collection yields the one `uint64` local; the return body contributes no
additional locals. Its local read compiles to `localGet` followed by `ret`.
The runtime-operation collector finds no helper operation, and the singleton
internal declaration contributes no external import. Evaluating the remaining
production constructors gives successful lowering. Its initializer table is
the actual compiler cache-name table throughout; no emptiness assumption or
independently supplied module is used.
:::

Successful lowering also determines the whole symbolic module. This lets us
reason about the actual compiler output before proving that every remaining
check succeeds.

:::theorem "uint64-identity-lowered-module-shape" (parent := "compiler") (owner := "w6") (tags := "conditional") (uses := "uint64-identity-fixture, compiler-cache-name-table") (lean := "FirBlueprint.Targets.uint64IdentityLoweredModuleShape") (autoDeps := false)
Assume `declarationParameterKinds? p d = some #[.uint64]` and
`lowerSupported p = .ok M`. Then $`M` has exactly one function $`F`, exported
under $`d.\mathit{name}`, with

$$`
\begin{aligned}
F.\mathit{params} &= [(a.\mathit{fvarId},\mathsf{uint64})], &
F.\mathit{results} &= [\mathsf{uint64}],\\
F.\mathit{locals} &= [], &
F.\mathit{body} &= [\mathsf{localGet}\ a.\mathit{fvarId},\mathsf{ret}].
\end{aligned}
`

Its initializer field is `cachedDeclarationNames p`. All other tables are
empty and its memory is absent. Thus the actual module is determined even
before using the separate cache-name calculation.
:::

:::proof "uint64-identity-lowered-module-shape" (uses := "uint64-identity-result-classification-from-parameters")
Invert successful supported lowering to recover ordinary lowering of the
same capture. Parameter classification determines the one parameter slot,
and the equal type annotations determine the result kind. The production
return equation gives `localGet; ret`. Simplifying the remaining lowering
constructors identifies the actual module, retaining its cache-name table.
This proof needs the lowering equation, not a separately supplied module shape
or a new source-scope assumption.
:::

The closed construction still has two compiler goals. Lowering now has a
checked conditional proof, whose classifier and type-scope premises are
discharged for this capture. Adaptation must validate the actual module that lowering produces.

:::theorem "uint64-identity-lowering" (parent := "frontier") (owner := "w6") (priority := "high") (uses := "uint64-identity-fixture") (lean := "FirBlueprint.Targets.uint64IdentityLowering") (autoDeps := false)
The fixed captured program $`p` lowers successfully: there is a symbolic module
$`M` such that `lowerSupported p = .ok M`.
:::

:::proof "uint64-identity-lowering" (uses := "uint64-identity-parameter-classification, uint64-identity-result-classification-from-parameters, uint64-identity-closure-flow, uint64-identity-type-scope, uint64-identity-lowering-of-type-scope")
Apply the conditional lowering theorem with the proved classifier and
signature-scope equations.
:::

### Validating and adapting the lowered output

The module-shape theorem reduces the compiler output to one function with
body `localGet; ret`. The remaining validation work is nevertheless more than
checking those two instructions: the module also retains an initializer table
computed from the source. We first isolate the equation for that table, then
separate FIR's symbolic validation from the adapter and Talos checks.

:::theorem "uint64-identity-cache-names" (parent := "frontier") (owner := "w6") (uses := "uint64-identity-fixture, compiler-cache-name-table") (lean := "FirBlueprint.Targets.uint64IdentityCacheEmpty") (autoDeps := false)
The fixed capture has an empty compiler cache-name table:
`cachedDeclarationNames p = #[]`.
:::

:::proof "uint64-identity-cache-names"
The collector starts with the empty accumulator and the production return
equation preserves it. This computation precedes validation.
:::

Validation gives another useful consequence of this shape. A cache initializer
must take no arguments, but the only function here takes one. Consequently, a
successfully validated output cannot contain any initializer name.

:::theorem "uint64-identity-cache-names-of-validation" (parent := "compiler") (owner := "w6") (tags := "conditional") (uses := "uint64-identity-fixture, compiler-cache-name-table, symbolic-module-validation") (lean := "FirBlueprint.Targets.uint64IdentityCacheNamesOfValidation") (autoDeps := false)
Assume `declarationParameterKinds? p d = some #[.uint64]`,
`lowerSupported p = .ok M` and $`\operatorname{Valid}_{\mathrm{sym}}(M)`.
Then `cachedDeclarationNames p = #[]`.
:::

:::proof "uint64-identity-cache-names-of-validation" (uses := "uint64-identity-lowered-module-shape")
Successful validation exposes the public initializer summary. In the actual
module, a name either fails function lookup or selects the one-parameter
identity; neither case meets the required nullary signature. If the initializer
array were nonempty, its first entry would contradict this summary.
:::

This implication does not close the unconditional cache-table goal: it assumes
validation. When proving validation itself, we must establish cache emptiness
independently, without using validation as its own justification.

:::theorem "uint64-identity-symbolic-validation" (parent := "frontier") (owner := "w6") (priority := "high") (uses := "uint64-identity-fixture, symbolic-module-validation") (lean := "FirBlueprint.Targets.uint64IdentityValidated") (autoDeps := false)
For every symbolic module $`M` such that `lowerSupported p = .ok M`,
$`\operatorname{Valid}_{\mathrm{sym}}(M)` holds.
:::

:::proof "uint64-identity-symbolic-validation" (uses := "uint64-identity-parameter-classification, uint64-identity-lowered-module-shape, uint64-identity-cache-names")
Use the actual lowered module shape and the independent empty cache table.
The production validator accepts its singleton function and export, with a
local read and return at the scalar ABI.
:::

:::theorem "uint64-identity-adaptation-of-validation" (parent := "compiler") (owner := "w6") (tags := "conditional") (uses := "uint64-identity-fixture, symbolic-module-validation") (lean := "FirBlueprint.Targets.uint64IdentityAdaptationOfValidation") (autoDeps := false)
Assume `declarationParameterKinds? p d = some #[.uint64]`,
`lowerSupported p = .ok M` and $`\operatorname{Valid}_{\mathrm{sym}}(M)`.
There is an adapted module $`T` such that `adapt M = .ok T`.
:::

:::proof "uint64-identity-adaptation-of-validation" (uses := "uint64-identity-lowered-module-shape, uint64-identity-cache-names-of-validation")
The two checked consequences identify the actual module and remove its
initializer table. Production adaptation translates its function to a single
`i64` parameter and result, with body `localGet 0; ret`. No terminal instruction
is appended after this explicit return. Kernel-checked computation proves the
Talos validator accepts the translated module; the supplied symbolic-validation
equation discharges the adapter's source guard. The adapter therefore returns
its actual output, rather than requiring a target module as an input certificate.
:::

:::theorem "uint64-identity-adaptation" (parent := "frontier") (owner := "w6") (priority := "high") (uses := "uint64-identity-fixture") (lean := "FirBlueprint.Targets.uint64IdentityAdaptation") (autoDeps := false)
For every symbolic module $`M` such that `lowerSupported p = .ok M`, there is
an adapted module $`T` such that `adapt M = .ok T`.
:::

:::proof "uint64-identity-adaptation" (uses := "uint64-identity-cache-names, uint64-identity-parameter-classification, uint64-identity-symbolic-validation, uint64-identity-adaptation-of-validation")
Apply the conditional adaptation theorem with the proved parameter
classification and symbolic validation of the actual lowered output.
:::

:::theorem "uint64-identity-export-package" (parent := "compiler") (owner := "w6") (tags := "open, statement-review") (uses := "generated-declaration-row, uint64-identity-fixture, supported-export-package") (autoDeps := false)
For the fixed capture $`p`, production lowering, adaptation and concrete host
resolution succeed. Write $`M`, $`T` and $`h` for their outputs. There is a
generated internal-declaration row for the captured return body and a concrete
supported-export package for its selected named export. They share the context,
source function and adapted-module indices. Their canonical export lookups
therefore select the same target function.
:::

:::proof "uint64-identity-export-package" (uses := "uint64-identity-parameter-classification, uint64-identity-closure-flow, supported-export, uint64-identity-package-of-pipeline, uint64-identity-generated-export-of-pipeline, uint64-identity-result-classification-from-parameters, uint64-identity-lowering, uint64-identity-adaptation")
Establish the {bpref "uint64-identity-parameter-classification"}[parameter classifier],
{bpref "uint64-identity-lowering"}[lowering] and
{bpref "uint64-identity-adaptation"}[adaptation] goals. Public result
classification follows from the parameter equation by the
{bpref "uint64-identity-result-classification-from-parameters"}[checked implication].

The checked {bpref "uint64-identity-generated-export-of-pipeline"}[joint construction]
then supplies the parameter row and supported export at the same context and
function. Empty imports and host resolution follow from the
{bpref "uint64-identity-package-of-pipeline"}[conditional package theorem].
The three input equations are proved for this capture.
Exact returned ABI also follows from scalar postcondition inversion below, so
the execution route needs no separate `spec.sourceResultKind` equality.
:::

### Relating the source and target entry states

Now suppose the static evidence has been supplied. To use the execution
lemmas, we must show that passing the scalar argument creates related source
and target states. A correct parameter count alone would not establish that
the value is represented in the right local slot, or that the initial runtime
and store agree. The following theorem derives those facts for the same
generated row used by the export proof.

:::theorem "uint64-identity-selected-entry" (parent := "execution") (owner := "w6") (tags := "conditional") (uses := "generated-declaration-row, uint64-identity-fixture, concrete-state-relation") (lean := "FirBlueprint.Targets.uint64IdentitySelectedEntry") (autoDeps := false)
Fix a {name FirTalos.Concrete.ConcreteGeneratedInternalDeclaration}`ConcreteGeneratedInternalDeclaration` row for $`p`, $`d` and the captured
return body, with context $`C`, symbolic module $`M`, source function $`F` and
adapted module $`T`. *Assume* the static equation
`declarationParameterKinds? p d = some #[.uint64]`.

For every $`x`, `StateRelated` holds from the empty source runtime and $`E_x`
to `initialStore M T.wasmModule`, the same row's
`row.targetFunction.toLocals [q_x]` and the module's initial witness. The single
physical argument also has exactly that target function's parameter count.
Runtime initialization, clear failure, physical local representation and arity
are conclusions.
:::

:::proof "uint64-identity-selected-entry" (uses := "concrete-runtime-relation, physical-value-relation")
Bind the one captured parameter to $`v_x`. The `uint64` physical-value relation
represents it by $`q_x`; the same generated row transports the successful
binding into its initialized target parameter locals. Module initialization
supplies the runtime relation and clear failure channel. Signature preservation
gives the parameter count.

The static input is the separate
{bpref "uint64-identity-parameter-classification"}[classifier goal]; this
conditional theorem does not prove that equation or construct its row. It
proves the complete `StateRelated` relation and arity, rather than the stronger
{bpref "lcnf-entry-condition"}[general entry frame]. That frame has additional
reuse, capacity, cache, ABI and handler-law requirements; the specialized
identity route below does not require it. The existing
{bpref "precise-call-entry"}[semantic parameter-binding theorem] describes
source ABI typing separately from this physical source/target relation.
:::

We can also state entry directly in terms of the argument lists passed by a
client. The exact argument relation is enough to construct parameter binding
and the full related initial state; the client need not supply either result.

:::theorem "uint64-identity-entry-from-arguments" (parent := "execution") (owner := "w6") (tags := "conditional") (uses := "uint64-identity-fixture, generated-declaration-row, physical-argument-row, concrete-state-relation") (lean := "FirBlueprint.Targets.uint64IdentityEntryOfRelatedArguments") (autoDeps := false)
Fix a generated row for $`p,d` and the captured return body, with context $`C`,
symbolic module $`M`, source function $`F` and adapted module $`T`. Assume
`declarationParameterKinds? p d = some #[.uint64]`.

Let `arguments` be a source argument array and `parameters` a physical argument
list. Fix any witness $`w` and suppose
`ConstructorArgumentsRelated w [.uint64] parameters arguments.toList`.
Then there is an environment $`E` such that:

* `bindParams d.params arguments = .ok E`;
* `StateRelated F {} E (initialStore M T.wasmModule)` holds for
  `row.targetFunction.toLocals parameters.reverse` and the module's initial witness;
* `parameters.length = row.targetFunction.numParams`.

The initial witness comes from the actual module, not from the supplied $`w`.
The source runtime is empty, and the target store is initialized from the
actual modules. The statement does not extend the export theorem to arbitrary
initial stores.
:::

:::proof "uint64-identity-entry-from-arguments" (uses := "uint64-identity-argument-shape, uint64-identity-selected-entry")
The argument-shape theorem extracts the common scalar $`x` and proves both
argument lists are the corresponding singletons. Source parameter binding
then computes. Apply the checked selected-entry theorem at $`x`; reversing a
singleton leaves the target argument unchanged. Its initial runtime relation,
clear failure channel, local-value relation and arity give the conclusions.
:::

:::theorem "uint64-identity-source-return" (parent := "execution") (owner := "w6") (uses := "uint64-identity-fixture, source-value-forms") (lean := "FirBlueprint.Targets.uint64IdentitySourceReturn") (autoDeps := false)
For every context $`C` and input $`x`, the captured return body evaluates from
$`E_x` to $`v_x`, preserving the empty runtime. More precisely, the code-body
relation {name FirTalos.Correctness.CodeEvaluates}`CodeEvaluates` holds as

`CodeEvaluates C {} E_x (.return a.fvarId) {} v_x`.
:::

:::proof "uint64-identity-source-return"
Looking up the parameter just bound in $`E_x` returns $`v_x`; the return rule
then establishes the code-body relation. The captured shape identifies this
return instruction with the actual declaration body. Executable machine
evaluation is supplied by the conditional export theorem below.
:::

:::theorem "uint64-identity-return-abi" (parent := "execution") (owner := "w6") (uses := "return-post") (lean := "FirBlueprint.Targets.uint64IdentityReturnPost") (autoDeps := false)
For every input $`x`, ABI kind $`\kappa`, final store $`s` and result list
$`w`, if `RefinedReturnPost {} v_x κ [] s w` holds, then
$`\kappa=\mathsf{uint64}` and `RefinedReturnPost {} v_x .uint64 [] s w` holds.
The complete runtime refinement, clear failure channel and exact result stack
are retained.
:::

:::proof "uint64-identity-return-abi" (uses := "physical-value-relation")
Extract the returned {name FirTalos.Concrete.PhysicalValueRel}`PhysicalValueRel`
witness. Its {name FirTalos.Concrete.PhysicalValueRel.semanticValueAtAbi}`semanticValueAtAbi`
consequence has only the `uint64` constructor for $`v_x`, forcing the ABI
equality. Substitute that equality while retaining the same runtime, witness,
physical value and result stack.
:::

### Composing execution and named entry

The source return and exact-ABI results can now be combined with the related
entry state. We first prove the export theorem from the source body, then
connect the named invocation to that body using the entry calculation above.
Both the row and export package must refer to the same compiler outputs.

:::theorem "uint64-identity-conditional-body-export" (parent := "execution") (owner := "w6") (tags := "conditional, program-instance, retire-after-return") (uses := "generated-declaration-row, uint64-identity-fixture, supported-export-package, executable_evaluation, concrete-export-termination, return-post") (lean := "FirBlueprint.Targets.uint64IdentityConditionalBodyExport") (autoDeps := false)
Fix a generated internal-declaration row for $`p`, $`d` and the captured return
body, and a concrete supported-export package at the same context $`C`,
symbolic module $`M`, source function $`F` and adapted module $`T`. Its host
package is $`h`, and its export name is the captured declaration's canonical
name `d.name.toString`. *Assume* the static equation
`declarationParameterKinds? p d = some #[.uint64]`.

For every source external implementation and every $`x`:

* the captured source program from $`\sigma_x` executes to the returned
  observation of $`v_x` with the empty runtime;
* that canonical target export, called on `[q_x]` from
  `initialStore M T.wasmModule`, terminates with
  `RefinedReturnPost {} v_x .uint64 []`.

The row, export package and classifier equation are the static premises.
Related entry, arity, source evaluation and target execution are conclusions.
:::

:::proof "uint64-identity-conditional-body-export" (uses := "uint64-identity-selected-entry, uint64-identity-source-return, uint64-identity-return-abi")
The row's canonical export equation and the package's export lookup identify
the target index. Their retained function lookups then identify the selected
target function. Apply the {bpref "uint64-identity-selected-entry"}[entry theorem]
to this row and classifier equation; transport its initialized locals and
arity along that derived function equality.

Use the {bpref "uint64-identity-source-return"}[actual source return] in
{name FirTalos.Concrete.ConcreteSupportedExport.correctReturn}`correctReturn`,
with `[q_x]` and empty caller tail. The package's program identity identifies
the source state with $`\sigma_x`. Strengthen each returned postcondition using
{bpref "uint64-identity-return-abi"}[the exact ABI consequence], preserving the
full return contract and fuel guarantee.

The fixed packages precede the arbitrary external implementation and input.
This theorem starts at source body entry. The
{bpref "uint64-identity-conditional-named-export"}[named-source/export theorem]
separately connects the actual named invocation to the same target guarantee.
The original-Lean semantic bridge remains separate. No general entry frame,
dynamic execution premise, target-function equality premise or
`spec.sourceResultKind` premise is needed.
:::

:::theorem "uint64-identity-conditional-named-export" (parent := "execution") (owner := "w6") (tags := "conditional, program-instance, retire-after-return") (uses := "generated-declaration-row, uint64-identity-fixture, supported-export-package, named-source-entry, executable_evaluation, concrete-export-termination, return-post") (lean := "FirBlueprint.Targets.uint64IdentityConditionalNamedExport") (autoDeps := false)
Fix a generated internal-declaration row for the captured declaration $`d`
and return body, and a concrete supported-export package for its canonical
name `d.name.toString`. They share the program $`p`, context $`C`, symbolic
module $`M`, symbolic function $`F` and adapted module $`T`; the resolved hosts
are $`h`. Assume `declarationParameterKinds? p d = some #[.uint64]`.

For every source external implementation and every input $`x`:

* the actual named source invocation `initialState p d.name #[v_x] {}`
  executes to `ReturnedObservation {} v_x`;
* the canonical concrete export, called on `[q_x]` from
  `initialStore M T.wasmModule`, terminates with
  `RefinedReturnPost {} v_x .uint64 []`.

The target postcondition refines the exact empty source runtime and retains
the clear failure channel and exact returned value and stack. The row, export
and classifier are fixed before the arbitrary external implementation and input.
:::

:::proof "uint64-identity-conditional-named-export" (uses := "uint64-identity-named-source-return, uint64-identity-conditional-body-export, run_done_soundness")
Specialize the checked named-source return to the empty runtime. Its state
calculation preserves that full runtime. Use its fuel-three run (two internal
next-steps and one terminal inspection) with runner soundness to obtain
executable evaluation. Retain the target conclusion of the conditional
body/export theorem with the same row, supported export and classifier
equation. The exact empty runtime in that return postcondition is unchanged.
:::

### Deriving the packages from compiler checks

We can now state the execution result using only equations about the actual
compiler pipeline. The construction above supplies the row and supported
export needed by the intermediate execution lemmas.

:::theorem "uint64-identity-conditional-pipeline-export" (parent := "execution") (owner := "w6") (tags := "conditional, program-instance, retire-after-return") (uses := "uint64-identity-fixture, abi-kinds-and-carriers, named-source-entry, executable_evaluation, concrete-export-termination, return-post") (lean := "FirBlueprint.Targets.uint64IdentityConditionalPipelineExport") (autoDeps := false)
Fix a symbolic module $`M`, adapted module $`T` and ABI kind $`\kappa`. Assume:

* `lowerSupported p = .ok M`;
* `adapt M = .ok T`;
* `abiKind? d.type = .ok (some κ)`;
* `declarationParameterKinds? p d = some #[.uint64]`.

For every source external implementation and every 64-bit unsigned input $`x`,
the named source invocation `initialState p d.name #[v_x] {}` executes to
`ReturnedObservation {} v_x`. The canonical target export `d.name.toString`,
called with `[q_x]` and the empty resolved-host environment from
`initialStore M T.wasmModule`, terminates with
`RefinedReturnPost {} v_x .uint64 []`.

The full postcondition preserves the empty source runtime, clear failure
channel and exact returned value and stack. The module outputs and classifier
equations are fixed before the input is chosen. Their existence for this
capture is still to be proved.
:::

:::proof "uint64-identity-conditional-pipeline-export" (uses := "uint64-identity-generated-export-of-pipeline, uint64-identity-conditional-named-export")
Construct the generated row and supported export together at their common
context and function. Apply the named-source/export theorem with that pair and
the parameter-classifier equation. Its empty source runtime and exact target
postcondition are unchanged. No execution premise or separate host-resolution
certificate is needed.
:::

For this identity, the result-classification input follows from parameter
classification. Removing that redundant premise gives an execution theorem
from three static equations. A further theorem below derives adaptation from
symbolic validation.

:::theorem "uint64-identity-export-of-classified-pipeline" (parent := "execution") (owner := "w6") (tags := "conditional, program-instance, retire-after-return") (uses := "uint64-identity-fixture, named-source-entry, executable_evaluation, concrete-export-termination, return-post") (lean := "FirBlueprint.Targets.uint64IdentityExportOfClassifiedPipeline") (autoDeps := false)
Fix a symbolic module $`M` and adapted module $`T`. Assume:

* `lowerSupported p = .ok M`;
* `adapt M = .ok T`;
* `declarationParameterKinds? p d = some #[.uint64]`.

For every source external implementation and every 64-bit unsigned input $`x`,
the named source invocation `initialState p d.name #[v_x] {}` executes to
`ReturnedObservation {} v_x`. With the empty resolved-host environment, the
canonical target export `d.name.toString`, called with `[q_x]` from
`initialStore M T.wasmModule`, terminates with
`RefinedReturnPost {} v_x .uint64 []`.

The source starts in the empty runtime; the full target postcondition retains
that runtime, the clear failure channel and exact value and stack. Compilation
outputs and classifier evidence are fixed before the input is chosen.
:::

:::proof "uint64-identity-export-of-classified-pipeline" (uses := "uint64-identity-result-classification-from-parameters, uint64-identity-conditional-pipeline-export")
Derive public result classification from the parameter-classifier equation.
Apply the pipeline-to-export theorem to the same modules and that derived
fact. All execution conclusions and initial-state conditions are retained.
:::

:::theorem "uint64-identity-export-of-validated-lowering" (parent := "execution") (owner := "w6") (tags := "conditional, program-instance, retire-after-return") (uses := "uint64-identity-fixture, symbolic-module-validation, named-source-entry, executable_evaluation, concrete-export-termination, return-post") (lean := "FirBlueprint.Targets.uint64IdentityExportOfValidatedLowering") (autoDeps := false)
Fix a symbolic module $`M`. Assume `declarationParameterKinds? p d = some #[.uint64]`,
`lowerSupported p = .ok M` and $`\operatorname{Valid}_{\mathrm{sym}}(M)`.
There is an adapted module $`T` with `adapt M = .ok T` such that, for every
source external implementation and every 64-bit unsigned input $`x`:

* `initialState p d.name #[v_x] {}` executes to `ReturnedObservation {} v_x`;
* with the empty resolved-host environment, the canonical export
  `d.name.toString`, called with `[q_x]` from `initialStore M T.wasmModule`,
  terminates with `RefinedReturnPost {} v_x .uint64 []`.

The adapted module is constructed before choosing an input. The full target
postcondition retains the empty source runtime, clear failure channel and exact
value and stack. Symbolic validation remains a hypothesis of this theorem.
:::

:::proof "uint64-identity-export-of-validated-lowering" (uses := "uint64-identity-adaptation-of-validation, uint64-identity-export-of-classified-pipeline")
Construct the adapted module from the checked adaptation theorem. Apply the
classified-pipeline execution theorem to that same module and its production
adaptation equation. No independent target, host package or execution premise
is needed.
:::

### Returning without changing the surrounding runtime

The identity body only reads its parameter. It neither allocates nor calls a
host operation, so its behavior should not depend on starting with an empty
heap or cache. We can prove this directly for the actual compiled output.
First we identify that output from the retained compiler equations, then run
its two instructions. This gives a stronger entry contract for this example
while leaving the static compiler obligations unchanged.

:::theorem "uint64-identity-adapted-module-shape" (parent := "compiler") (owner := "w6") (tags := "conditional") (uses := "uint64-identity-fixture") (lean := "FirBlueprint.Targets.uint64IdentityAdaptedModuleShape") (autoDeps := false)
Assume `declarationParameterKinds? p d = some #[.uint64]`,
`lowerSupported p = .ok M` and `adapt M = .ok T`.
Then `T.wasmModule` has one function, at index zero, with one `i64` parameter,
one `i64` result, no additional locals and body `[.localGet 0, .ret]`.
Its sole export maps `d.name.toString` to index zero. Its imports, globals and
data segments are empty, and it declares no memory.

This is an equality for the production adapter's output. No separately chosen
target module is a premise.
:::

:::proof "uint64-identity-adapted-module-shape" (uses := "uint64-identity-lowered-module-shape, uint64-identity-cache-names-of-validation")
Successful adaptation supplies symbolic validation. The symbolic shape and
validation then force the actual cache table to be empty. Calculate adaptation
of that shape, including the target validator, and identify its unique output
with $`T`.
:::

:::theorem "uint64-identity-target-run" (parent := "execution") (owner := "w6") (tags := "conditional, program-instance, retain-control") (uses := "uint64-identity-fixture") (lean := "FirBlueprint.Targets.uint64IdentityTargetRun") (autoDeps := false)
Assume the same classification, lowering and adaptation equations. Use the
{ref "target-fuel-runner"}[executable target runner] notation introduced above.
For every host type, store $`S`, host environment $`H`, input $`x` and natural number
$`n`, the canonical export selects index zero and
$$`
\operatorname{run}_{n+1}(T.\mathrm{wasmModule},0,S,[q_x],H)
  = \operatorname{Success}([q_x],S).
`
The entire store is unchanged. This target-only fact requires no relation to
a source runtime and no condition on the host environment.
:::

:::proof "uint64-identity-target-run" (uses := "uint64-identity-adapted-module-shape")
Substitute the actual module shape. Function entry places $`q_x` in local zero;
`localGet 0` copies it to the operand stack and `ret` returns it. Neither
instruction changes the store. Calculation of the runner proves the equation
for every positive fuel value.
:::

Positive target fuel here does not mean that only one instruction runs. The
source calculation uses two internal transitions and a terminal inspection;
the target runner accounts for fuel differently. These are bounds for two
executables, not a claim that their step counts agree.

:::theorem "uint64-identity-export-from-related-runtime" (parent := "execution") (owner := "w6") (tags := "conditional, program-instance, retire-after-return") (uses := "uint64-identity-fixture, symbolic-module-validation, concrete-runtime-relation, named-source-entry, executable_evaluation, concrete-export-termination, return-post") (lean := "FirBlueprint.Targets.uint64IdentityExportFromRelatedRuntime") (autoDeps := false)
Fix a symbolic module $`M`. Assume `declarationParameterKinds? p d = some #[.uint64]`,
`lowerSupported p = .ok M` and $`\operatorname{Valid}_{\mathrm{sym}}(M)`.
There is an adapted module $`T` with `adapt M = .ok T` such that the following
holds for every source external implementation, runtime $`r`, concrete store
$`S`, witness $`w` and input $`x`.

Suppose `ConcreteRuntimeRel S.host.runtime w r` and `S.host.failure? = none`.
Then:

* `initialState p d.name #[v_x] r` executes to `ReturnedObservation r v_x`;
* with the empty resolved-host environment, the canonical export
  `d.name.toString`, called with `[q_x]` from $`S`, terminates with
  `RefinedReturnPost r v_x .uint64 []`.

Compilation fixes $`T` before the runtime and input are chosen. The related
runtime may contain existing heap objects, globals and external history.
The relation and clear failure channel are entry hypotheses; this theorem does
not assert correctness for unrelated source and target states.
:::

:::proof "uint64-identity-export-from-related-runtime" (uses := "uint64-identity-adaptation-of-validation, uint64-identity-named-source-return, uint64-identity-target-run, run_done_soundness")
Construct $`T` from symbolic validation. The named source run returns $`v_x`
and preserves $`r`; runner soundness gives executable evaluation. The target
run returns $`q_x` and preserves $`S`. The initial witness $`w` therefore still
relates their final runtimes, the failure channel stays clear, and the scalar
value relation supplies the exact returned stack. Fuel monotonicity turns the
successful target run into export termination.
:::

This result extends the empty-runtime guarantee above. It does not establish
the general compiler entry frame: the argument uses the particular captured
identity and its computed target body. The next theorem supplies its static
classification, lowering and validation for the initialized-store case.

### Completing the fixed example

The conditional theorem already gives execution for every input once the
compiler checks are known. The fixed-capture theorem below proves those facts and selects the output
modules before any invocation.

:::theorem "uint64-identity-export-instance" (parent := "execution") (owner := "w6") (uses := "uint64-identity-fixture, executable_evaluation, concrete-export-termination, return-post") (tags := "program-instance, retire-after-return") (lean := "FirBlueprint.Targets.uint64IdentityExportInstance") (autoDeps := false)
For the fixed captured program $`p`, production lowering, adaptation and
concrete host resolution succeed, yielding one symbolic module $`M`, adapted
package $`T` and host package $`h` before the inputs are chosen. For every
64-bit unsigned $`x` and every source external implementation:

* the named source invocation on $`v_x` executes to a return of that value
  with the empty runtime;
* its selected named concrete export, called on `[q_x]` from
  `initialStore M T.wasmModule`, terminates with
  `RefinedReturnPost {} v_x .uint64 []`.

The result ABI is `uint64`. Each invocation starts from the source and target
initial states given above.
:::

::::proof "uint64-identity-export-instance" (uses := "uint64-identity-parameter-classification, uint64-identity-lowering, uint64-identity-symbolic-validation, uint64-identity-export-of-validated-lowering, uint64-identity-package-of-pipeline")
The classification and scope equations give actual supported lowering.
The resulting symbolic module validates and adapts. Its return-only body
resolves empty hosts. Apply the fixed-pipeline execution theorem for every
scalar input and source external implementation.
::::

## The actual binary Nat-add capture
%%%
tag := "nat-add-capture-walkthrough"
htmlSplit := .never
%%%

The next arithmetic example begins with the ordinary Lean definition
{name FirBlueprint.Targets.sourceNatAdd}`sourceNatAdd`:

```
def sourceNatAdd (left right : Nat) : Nat := left + right
```

The compiler goal is to preserve each successful invocation of the captured
LCNF program on the reviewed represented-input/resource domain. The checked
source sum theorem below is available application evidence; it is not the
remaining compiler-preservation obligation.

Both arguments are runtime inputs. Neither is a fixed literal. The production
LCNF capture and existing constructor reifier retain its final impure program
as {name FirBlueprint.Targets.natAddProgram}`natAddProgram`. Re-quotation and
kernel-checked readback identify this artifact structurally. They do not prove
that Lean's source-to-LCNF compilation preserves the meaning of the original
definition.

:::definition "nat-add-capture" (parent := "contracts") (owner := "w6") (uses := "lcnf_phase_program") (lean := "FirBlueprint.Targets.natAddProgram") (autoDeps := false)
Write $`p_+` for `natAddProgram` and $`e_+` for its selected declaration
`natAddDeclaration`, named `sourceNatAdd`. Write $`x,y` for that declaration's
two retained parameter identifiers and $`z` for the result identifier of its
retained let declaration `natAddCall`. These names denote the generated
binders, not independently chosen fixture names. The only other declaration is
`natAddExternalDeclaration`, named `Nat.add`.
:::

:::theorem "nat-add-capture-shape" (parent := "compiler") (owner := "w6") (uses := "nat-add-capture") (lean := "FirBlueprint.Targets.natAddCaptureSignatures, FirBlueprint.Targets.natAddCaptureOwnership, FirBlueprint.Targets.natAddCaptureBody, FirBlueprint.Targets.natAddCaptureDistinct") (autoDeps := false)
The declaration array of $`p_+` consists, in order, of $`e_+` and the `Nat.add`
external. Both have two parameters and result type `LCNF.ImpureType.tobject`;
all four parameter types and the let result type are that same canonical
expression. All four parameter borrow flags are `true`. Both declarations are
safe, nonrecursive and have no level parameters. The two entry binders are
distinct and the let result binder is fresh for both. The complete entry body
and external are rendered below:

```
entry sourceNatAdd(x : tobj borrowed, y : tobj borrowed) : tobj :=
  let z : tobj := Nat.add(x, y)
  return z
extern Nat.add(tobj borrowed, tobj borrowed) : tobj
  := all: lean_nat_add
```

Here `tobj` renders the canonical impure `tobject` expression. The call is
exactly `.fap` on the two parameter `.fvar` arguments. The external has one
standard entry, with backend name `all` and symbol `lean_nat_add`.
There are no literal bindings, increments,
decrements or additional body instructions. Borrowing was inferred by the
compiler from the displayed ordinary source; no annotation or body rewrite
was introduced to obtain this shape.
:::
:::proof "nat-add-capture-shape"
The signature, borrow/attribute and complete-body equations are checked by
constructor reduction. The binder inequalities are checked by decision.
These are structural facts about the retained artifact, not source evaluation,
production backend acceptance or correctness of the external implementation.
:::

The body fits the three proposed
{bpref "nat-fragment-source-rules"}[Nat syntax rules]: start with the two
parameters, apply the addition-let rule once, then return the fresh result.
The literal rule is used zero times. The closure also has the proposed two
declarations. The finite `SourceProgram` judgment and body membership checker
make this structural question precise; the checked
{bpref "nat-add-fragment-membership"}[fragment-membership theorems] establish
both source membership and the independent canonical profile for this actual
capture. Operational soundness remains open.
In particular, canonical type
expressions do not themselves prove the production classifier or
`WasmSupported` equations.

:::theorem "nat-add-capture-entry-staging" (parent := "execution") (owner := "w6") (uses := "nat-add-capture, named-source-entry, executable_step_function") (lean := "FirBlueprint.Targets.natAddNamedEntryStep, FirBlueprint.Targets.natAddCapturedCallStage") (autoDeps := false)
For any source external implementation, runtime and two semantic argument
values, named invocation of $`e_+` enters its retained body in one internal
step, binding those values to $`x,y`. The entire runtime is unchanged and
there is no apply or cache frame. From that body state, one further step saves
the let/return continuation in a bind frame and invokes `Nat.add` on exactly
the two supplied values. This second step stages a call; it has not invoked
the external handler or established that either value denotes a natural.
:::
:::proof "nat-add-capture-entry-staging" (uses := "nat-add-capture-shape, nat-add-source-staging")
Reduce the actual declaration lookup and exactly saturated two-parameter
entry. Then apply the checked staging lemma to the actual call and reduce
the two environment lookups using the retained binder inequalities.
:::

:::definition "nat-add-capture-result" (parent := "contracts") (owner := "w6") (uses := "nat-add-capture, source-runtime-model, semantic-natural-response, machine_configuration_tuple") (lean := "FirBlueprint.Targets.natAddCapturedFinalValue, FirBlueprint.Targets.natAddCapturedFinalRuntime, FirBlueprint.Targets.natAddCapturedFinalState") (autoDeps := false)
Fix an initial source runtime $`r`, argument values $`u,v` and naturals $`a,b`.
Write $`w_+` for
{name FirBlueprint.Targets.natAddCapturedFinalValue}`natAddCapturedFinalValue r a b`,
the source literal value for $`a+b`. Write $`r_+` for
{name FirBlueprint.Targets.natAddCapturedFinalRuntime}`natAddCapturedFinalRuntime r u v a b`.
It uses the canonical natural response's heap, allocation cursor and world,
retains the initial globals, and appends the `Nat.add` event with arguments
$`u,v` and result $`w_+` to the initial trace. Finally, write $`\sigma_+` for
{name FirBlueprint.Targets.natAddCapturedFinalState}`natAddCapturedFinalState r u v a b`.
This state yields $`w_+` with runtime $`r_+` and no pending frames or joins;
its environment retains the two caller parameter bindings and the result
binding. These definitions prescribe an outcome for arbitrary values and
naturals. The execution theorem proves it is reached when the argument values
denote those naturals.
:::

The {bpref "nat-add-capture-totality"}[complete source theorem] now composes
the actual lookup, request preparation, validation handler, resumption, result
binding and return. Its only premises are `NatArgument` for each of the two
inputs in the initial runtime. It proves five executable transitions to the
canonical final state, followed by a `.done` inspection of the returned sum.
The five transitions are:

:::table +header
*
  * Transition
  * Source-machine action
*
  * 1. Enter
  * Resolve the named two-parameter entry and bind both actual inputs.
*
  * 2. Stage
  * Save the let/return continuation and invoke `Nat.add` on the two values.
*
  * 3. Call and resume
  * Resolve the actual external declaration, construct its request, execute the validation handler and resume with the sum. This is one `executeStep`, which appends the event.
*
  * 4. Bind
  * Restore the saved caller environment, bind the result and continue at its return.
*
  * 5. Return
  * Read the result binding and yield it with no pending frame. The next inspection is `.done`, not a sixth transition in `ExecSteps`.
:::

The {bpref "nat-add-realization"}[handler contract] supplies availability and
the full canonical sum response from the two decoded inputs, rather than an
assumed successful-handler equation. The older
{bpref "nat-add-literal-prefix"}[two-literal producer] establishes a different
prefix; it is not the all-input proof for this parameterized function.

Freshness is unnecessary for this successful path and for the result to denote
the sum. It matters when preserving old cells: the separate
{bpref "nat-add-capture-preservation"}[source-heap preservation theorem] assumes
{bpref "source-heap-freshness"}[`SourceHeapFresh`] and proves that every old
successful raw or live-cell lookup is unchanged, both operand meanings survive,
and the final heap is fresh. This includes old cells unrelated to the operands.
The {bpref "nat-add-capture-runtime-effects"}[globals, world and trace equations]
need no freshness assumption: globals/world stay fixed and exactly one actual
`Nat.add` event is appended. These are source-machine results; none supplies a
concrete Wasm entry relation or target capacity bound.

:::table +header
*
  * Boundary
  * Checked here or available
  * Remaining obligation
*
  * Source
  * {bpref "nat-add-capture-totality"}[Exact five-transition named execution] and a returned sum from just two decoded inputs; {bpref "nat-add-capture-preservation"}[source old-cell/operand preservation and final freshness] under `SourceHeapFresh`; unconditional globals/world/one-event equations.
  * The encoded-sum theorem uses these facts. Correspondence with the original Lean function needs its own semantic bridge.
*
  * Backend
  * The {bpref "nat-add-compiler-preservation"}[fixed-capture theorem] derives successful lowering, adaptation and host resolution. The {bpref "nat-add-generated-module"}[output theorem] identifies its function, import and export rows.
  * The {bpref "nat-add-compiled-package"}[package] is independent of invocation inputs.
*
  * Invocation
  * Exactly two arguments enter without an extra apply/cache continuation. Execution needs only their `NatArgument` facts; freshness is a separate source-preservation condition.
  * The {bpref "nat-add-immediate-entry"}[immediate-input construction] supplies all invocation premises for an initialized store when the sum fits an immediate word.
*
  * Implementation
  * The source dispatcher and the {bpref "nat-runtime-implementation"}[concrete addition provider] agree on represented operands. The provider reads immediate, promoted and multi-limb inputs.
  * Select this provider in the invocation store. Linking a resident Wasm implementation would require its own proof at the same import contract.
*
  * Resources
  * This captured body has no increment, decrement or closure-allocation instruction.
  * For already represented inputs, the {bpref "natural-import-budgeted-step"}[call proof] consumes at most the available bytes and leaves the budget less `naturalAllocationBytes(a+b)`. Encoding new inputs has its own cost.
:::

For this RC-free source body, two parameter values may alias the same live
natural cell. `NatArgument` also permits a live ordinary natural cell whose
reference count is zero: decoding and the borrowed addition do not decrement
it. No positive-count restriction is needed merely to read these inputs in
the source machine. Such source states need not have a valid concrete
representation. This is a diagnostic about source decoding and execution,
not permission to pass malformed heaps in the public invocation domain.
The concrete invocation must independently establish coherent
ownership, reference counts, persistence and natural-cell layout through
{name Fir.Wasm.Concrete.LiveHeapRel}`LiveHeapRel` and the full runtime relation.
The source literal and Nat-handler result tagging bound
{name Fir.LeanIR.Impure.maxTaggedPayload}`maxTaggedPayload` is $`2^{63}-1`,
whereas the concrete immediate bound
{name Fir.Wasm.Concrete.maxImmediatePayload}`maxImmediatePayload` is $`2^{31}-1`.
`NatArgument` itself accepts arbitrary `UInt64` tagged payloads; target
representation of a larger tag requires a proved promoted-tag relation and
capacity. Source allocation
count alone is therefore not a physical memory bound. The concrete cost
{name Fir.Wasm.Concrete.naturalAllocationBytes}`naturalAllocationBytes`
distinguishes immediate, promoted-tag and heap-natural results. The checked
{name Fir.Wasm.Concrete.MemoryState.FrontierInvariant.allocateNatural_eq_ok_of_budget}`allocateNatural_eq_ok_of_budget`
derives successful allocation and the remaining budget. The
{bpref "nat-add-primitive-return"}[primitive call] retains that residual budget.
The {bpref "nat-add-compiler-preservation"}[export proof] uses the Nat fragment
theorem with the same charge. The
{bpref "nat-add-export-instance"}[encoded-sum theorem] also decodes the final word.
The {bpref "nat-add-executable"}[runner] computes the carry from $`2^{64}-1`
plus one at Talos fuel one. The two inputs and result bring the cursor
to 1112, including the 1024-byte prefix.

## A multi-step Nat fragment program
%%%
tag := "nat-fragment-multistep-example"
htmlSplit := .never
%%%

The program is written directly in final impure LCNF. Its declaration array
places the imported `Nat.add` before the two-argument entry. The body first
binds the literal 1, then binds $`a+b`, $`a+1` and their sum, and returns the
last local. Both operands and intermediate results can be read by later lets.

:::theorem "nat-fragment-multistep-membership" (parent := "execution") (uses := "nat-fragment-source-rules, nat-fragment-backend-profile") (tags := "program-instance, retain-control") (lean := "FirBlueprint.Targets.NatFragment.multiStepSource, FirBlueprint.Targets.NatFragment.multiStepCanonical") (autoDeps := false)
The four-let program satisfies both the source rules and the
canonical object annotations required for
{bpref "nat-fragment-compiler-preservation"}[fragment preservation].
The same facts feed the executable runner and the decoded binary proof.
:::
:::proof "nat-fragment-multistep-membership" (uses := "nat-fragment-body-check, nat-add-fragment-membership")
Check the literal, three additions and return with the Boolean
body checker. Use the shared addition declaration and check the
two parameters and every binder at the canonical object type.
:::

:::definition "nat-fragment-plan" (parent := "contracts") (uses := "nat-fragment-formula, nat-fragment-runner") (lean := "FirBlueprint.Targets.NatFragment.multiStepProgram, FirBlueprint.Targets.NatFragment.Multi.plan, FirBlueprint.Targets.NatFragment.Multi.beforeLast") (autoDeps := false)
The analysis records the answer $`2a+b+1` and the four forms for
$`1`, $`a+b`, $`a+1` and $`2a+b+1`. The cursor before the final
addition includes the input allocations and the two partial sums.
The literal one is immediate.
:::


:::theorem "nat-fragment-diagonal" (parent := "execution") (uses := "nat-fragment-plan, nat-fragment-first-unpaid") (tags := "program-instance, retain-control") (lean := "FirBlueprint.Targets.NatFragment.Multi.exactPlan, FirBlueprint.Targets.NatFragment.Multi.demands, FirBlueprint.Targets.NatFragment.Multi.required, FirBlueprint.Targets.NatFragment.Multi.diagonal, FirBlueprint.Targets.NatFragment.Multi.firstOver") (autoDeps := false)
The analysis of this program is exactly the displayed plan. Its
source fuel threshold is 13. For equal inputs the required end fits
exactly when each input has at most 107374152 limbs. With 107374153
limbs, the two inputs and partial sums fit. The final addition fails
by at least eight bytes.
:::
:::proof "nat-fragment-diagonal" (uses := "nat-fragment-rectangle, nat-add-space")
One entry, one literal, three transitions per addition, a return
and a terminal inspection give 13. For input width $`w` the two
partial sums have width at most $`w+1` and the final result at
most $`w+2`. Five object headers and at most $`5w+4` limbs fit
after the reserved prefix at the stated bound. Above it, even five
objects each as wide as the input are too large.
:::


:::theorem "nat-fragment-multistep-run" (parent := "execution") (uses := "nat-fragment-plan, nat-fragment-runner") (tags := "program-instance, retain-control") (lean := "FirBlueprint.Targets.NatFragment.Multi.invocation") (autoDeps := false)
One generated export realizes this bound and the first unpaid trap.
At Talos fuel one, inputs 10 and 15 give 36. Two copies of $`2^{31}-1`
give 6442450942. Two copies of $`2^{64}-1` give 55340232221128654846.
These are decoded naturals in the host-provider model.
:::
:::proof "nat-fragment-multistep-run" (uses := "nat-fragment-diagonal, nat-fragment-executable, nat-fragment-multistep-membership")
Apply the universal theorem at the checked program and substitute
the plan. On the diagonal, the answer becomes $`3a+1`. Evaluate
the small costs and use the one-limb bounds for the carry examples.
The address-space result is a symbolic bound in the model.
:::



### Unread arguments and forward references

:::definition "nat-fragment-double-runner" (parent := "contracts") (uses := "nat-fragment-runner, nat-fragment-reads") (lean := "FirBlueprint.Targets.NatFragment.Double.prog, FirBlueprint.Targets.NatFragment.Double.read?") (autoDeps := false)
The `twice` entry computes the sum of its first argument with itself.
The runner prepares that natural and zero, then passes the supplied
arbitrary Wasm value in the second slot.
:::


:::theorem "nat-fragment-double" (parent := "execution") (uses := "nat-fragment-double-runner, nat-fragment-source-rules, nat-fragment-backend-profile") (lean := "FirBlueprint.Targets.NatFragment.Double.source, FirBlueprint.Targets.NatFragment.Double.canonical, FirBlueprint.Targets.NatFragment.Double.used, FirBlueprint.Targets.NatFragment.Double.returns, FirBlueprint.Targets.NatFragment.Double.same, FirBlueprint.Targets.NatFragment.Double.cost, FirBlueprint.Targets.NatFragment.Double.fits, FirBlueprint.Targets.NatFragment.Double.invocation") (autoDeps := false)
The source needs six fuel units and a natural first argument under
the heap and first-pointer bounds. The second argument is arbitrary.
From the initial store the compiled runner returns $`2n` precisely
at positive gas when $`2n` has at most 268435388 limbs.
:::
:::proof "nat-fragment-double" (uses := "nat-fragment-source-domain, nat-fragment-export-independence, nat-fragment-executable, nat-fragment-rectangle, nat-add-space")
Check the body and simplify its read list. Replace the second
physical argument by the encoding of zero. Only the input and
its double can allocate. Their widths differ by at most one limb,
so a carry at the last affordable input width crosses the limit.
:::


:::definition "nat-fragment-forward-program" (parent := "contracts") (uses := "nat-fragment-reads, source-runtime-model") (lean := "FirBlueprint.Targets.NatFragment.Forward.prog, FirBlueprint.Targets.NatFragment.Forward.large, FirBlueprint.Targets.NatFragment.Forward.future, FirBlueprint.Targets.NatFragment.Forward.zero, FirBlueprint.Targets.NatFragment.Forward.finish, FirBlueprint.Targets.NatFragment.Forward.result") (autoDeps := false)
Pass a pointer to the next free location in the empty heap. The
first let materializes $`2^{63}`. The next adds the borrowed input
to that literal.
:::


:::theorem "nat-fragment-forward" (parent := "execution") (uses := "nat-fragment-forward-program, nat-fragment-source-rules, nat-fragment-backend-profile") (tags := "program-instance, retain-control") (lean := "FirBlueprint.Targets.NatFragment.Forward.source, FirBlueprint.Targets.NatFragment.Forward.canonical, FirBlueprint.Targets.NatFragment.Forward.rejected, FirBlueprint.Targets.NatFragment.Forward.returns") (autoDeps := false)
The entry decoder fails even though the initial heap satisfies
the cursor bound and the source returns $`2^{64}` at fuel seven.
The offending input has no related word.
:::
:::proof "nat-fragment-forward" (uses := "nat-fragment-necessary, nat-fragment-admission, nat-add-realization")
The literal allocates exactly the referenced location, so the two
operands resolve to the same live natural by the time of the call.
Replay the handler and the return, then apply the exact fuel bound.
This explains the separate pointer premise in the
{bpref "nat-fragment-source-domain"}[source criterion].
:::


### How much heap freshness does representation give?

:::definition "nat-source-duplicate" (parent := "contracts") (uses := "source-heap-freshness, concrete-runtime-relation") (lean := "FirBlueprint.Targets.NatFragment.Source.Shadow.input, FirBlueprint.Targets.NatFragment.Source.Shadow.single, FirBlueprint.Targets.NatFragment.Source.Shadow.duplicate, FirBlueprint.Targets.NatFragment.Source.Shadow.x, FirBlueprint.Targets.NatFragment.Source.Shadow.y") (autoDeps := false)
Prepare $`2^{63}` at location zero and a tagged zero. Append a
second entry with key zero and arbitrary contents behind the live
cell in the semantic heap list.
:::


:::theorem "nat-source-shadow" (parent := "execution") (uses := "nat-source-duplicate, nat-source-run, nat-add-outcomes") (tags := "program-instance, retain-control") (lean := "FirBlueprint.Targets.NatFragment.Source.Shadow.same, FirBlueprint.Targets.NatFragment.Source.Shadow.notFresh, FirBlueprint.Targets.NatFragment.Source.Shadow.transport, FirBlueprint.Targets.NatFragment.Source.Shadow.invocation") (autoDeps := false)
One compiled addition and one concrete store work for every
hidden cell. Key uniqueness fails, yet the runtime remains related,
the source invariant and return theorem hold, and the export
terminates with a related sum.
:::
:::proof "nat-source-shadow" (uses := "nat-source-sound, nat-add-fragment-membership, nat-add-preparation, nat-add-run-boundary")
The first entry wins every lookup at zero. At all other keys
both lists give the same answer as well. The longer list meets the
release bound at cursor 1064. Apply the source theorem with the
lookup bound and pay 40 bytes for the result.
:::


## Positive charges at a generated entry

:::definition "nat-rooted-example" (parent := "contracts") (uses := "nat-rooted-invocation, unified-program-meter, address-space-zero") (lean := "FirBlueprint.Targets.NatFragment.Provider.Paid") (autoDeps := false)
Record a validated entry with its measured fuel threshold, a
reserve equal to the charge, a decoded Wasm result and
a proof excluding uniform address safety for the installed pair.
:::


:::theorem "nat-paid-instance" (parent := "execution") (uses := "nat-rooted-example, nat-fragment-source-rules, nat-fragment-backend-profile, invocation-budget") (lean := "FirBlueprint.Targets.NatFragment.Provider.paid") (autoDeps := false)
For any canonical program in this fragment, take two immediate inputs,
the predicted fuel, price and answer, and enough address space. The
compiled invocation returns the predicted answer. The same program
cannot satisfy the uniform address law for the addition handler.
:::
:::proof "nat-paid-instance" (uses := "nat-rooted-compile, nat-uniform-incompatible")
Use the entry and decoder supplied by compilation at the predicted
price. Separately apply the local addition obstruction to the
generated module and its resolved table.
:::

:::theorem "nat-rooted-promotions" (parent := "execution") (uses := "nat-rooted-example, nat-add-capture, nat-fragment-plan") (tags := "program-instance, retain-control") (lean := "FirBlueprint.Targets.NatFragment.Provider.promotedAdd, FirBlueprint.Targets.NatFragment.Provider.promotedMulti") (autoDeps := false)
Adding one to 2147483647 takes six source fuel units and 40
target bytes. The four-binding example on two copies of 2147483647
takes thirteen source fuel units and 120 bytes. The respective
decoded results are 2147483648 and 6442450942 at every positive
Wasm depth.
:::
:::proof "nat-rooted-promotions" (uses := "nat-paid-instance, nat-add-fragment-membership, nat-fragment-multistep-membership, nat-fragment-diagonal")
Substitute the two plans in the general invocation result.
The literal one costs zero. Each of the three additions in
the second plan produces a promoted tag.
:::


:::definition "nat-partial-env" (parent := "contracts") (uses := "nat-fragment-double-runner, nat-body-bindings") (lean := "FirBlueprint.Targets.NatFragment.Double.partialEnv, FirBlueprint.Targets.NatFragment.Double.price") (autoDeps := false)
Bind only the first parameter of the doubling body. Reserve
zero bytes through 1073741823 and 40 above it.
:::


:::theorem "nat-partial-double" (parent := "execution") (uses := "nat-partial-env, nat-body-prediction, nat-rooted-invocation") (tags := "program-instance, retain-control") (lean := "FirBlueprint.Targets.NatFragment.Double.predict, FirBlueprint.Targets.NatFragment.Double.partialInvocation") (autoDeps := false)
One compiled doubling export works for every immediate input
and every second Wasm value. The second source binding is absent.
The body returns from fuel five with the stated charge. Every
positive Wasm depth returns the decoded double.
:::
:::proof "nat-partial-double" (uses := "nat-body-layout, nat-body-paid, nat-generated-entry, nat-rooted-refinement, nat-fragment-double")
Remove the unread parameter and keep the first word. The
predictor substitutes zero in the unread slot. Doubling crosses
the immediate boundary exactly above 1073741823 and needs at
most one limb throughout this input range.
:::


## Three possible traps on one entry

:::definition "nat-pressure-store" (parent := "contracts") (uses := "nat-rooted-invocation, invocation-budget") (lean := "FirBlueprint.Targets.NatFragment.Body.AtCursor, FirBlueprint.Targets.NatFragment.Body.consumed, FirBlueprint.Targets.NatFragment.Body.shifted") (autoDeps := false)
Start with no live objects at an aligned cursor between the
heap base and the wasm32 limit, inclusive. Use a zero-filled
prefix of that length in the mathematical store.
:::


:::theorem "nat-pressure-shift" (parent := "execution") (uses := "nat-pressure-store, lcnf-entry-condition") (lean := "FirBlueprint.Targets.NatFragment.Body.emptyAt, FirBlueprint.Targets.NatFragment.Body.shift") (autoDeps := false)
Moving the cursor this way preserves the initial frame with
empty reuse facts and zero reservation, including both
parameter words and the installed handler laws.
:::
:::proof "nat-pressure-shift" (uses := "nat-rooted-frame, nat-fragment-compiler-acceptance")
Rebuild the frontier at the end of the prefix. There are no
live cells, and the linked module has no cache initializers.
:::


:::definition "nat-pressure-requests" (parent := "contracts") (uses := "nat-fragment-plan, nat-rooted-invocation") (lean := "FirBlueprint.Targets.NatFragment.Multi.Profile, FirBlueprint.Targets.NatFragment.Multi.args, FirBlueprint.Targets.NatFragment.Multi.stop?") (autoDeps := false)
Give both arguments of `(a + b) + (a + 1)` the largest immediate
value, 2147483647. Compare free space with 40, 80 and 120 bytes
in order, recording the first failing cursor and sum.
:::


:::theorem "nat-pressure-entry" (parent := "execution") (uses := "nat-pressure-requests, nat-pressure-store, nat-body-classification, nat-body-prediction, lcnf-entry-condition") (tags := "program-instance, retain-control") (lean := "FirBlueprint.Targets.NatFragment.Multi.used, FirBlueprint.Targets.NatFragment.Multi.decoded, FirBlueprint.Targets.NatFragment.Multi.predict, FirBlueprint.Targets.NatFragment.Multi.scan, FirBlueprint.Targets.NatFragment.Multi.pressure") (autoDeps := false)
Fix one compiled export, the two argument words and the FIR
observation. The body needs fuel 12 and a safe reserve of 120.
With zero bytes promised, the export returns 6442450942 exactly
when at least 120 bytes remain. Below 40 it traps on 4294967294.
From 40 through 79 it traps on 2147483648 after consuming 40.
From 80 through 119 it traps on 6442450942 after consuming 80.
:::
:::proof "nat-pressure-entry" (uses := "nat-fragment-multistep-membership, nat-generated-entry, nat-rooted-refinement, nat-pressure-shift, nat-body-boundary, nat-fragment-multistep-run, source-meter-safety")
Both parameters occur. The literal is immediate, and each
addition promotes to a single limb. Evaluate the scan, vary
the cursor in the frame and identify the same source
observation by the fuel-12 run. The proof reasons about the
array size symbolically.
:::


## An unused import and a constant result

:::definition "nat-constant-entry" (parent := "contracts") (uses := "nat-fragment-source-rules, nat-fragment-profile") (lean := "FirBlueprint.Targets.NatFragment.Constant.prog, FirBlueprint.Targets.NatFragment.Constant.shape") (autoDeps := false)
The entry `seven` ignores both parameters, binds the literal
seven and returns it. The module retains the addition declaration.
:::


:::theorem "nat-constant-run" (parent := "execution") (uses := "nat-constant-entry, unified-program-meter, address-space, nat-rooted-handlers") (tags := "program-instance, retain-control") (lean := "FirBlueprint.Targets.NatFragment.Constant.source, FirBlueprint.Targets.NatFragment.Constant.canonical, FirBlueprint.Targets.NatFragment.Constant.layout, FirBlueprint.Targets.NatFragment.Constant.measured, FirBlueprint.Targets.NatFragment.Constant.invocation") (autoDeps := false)
The named call on any two values and any runtime returns seven
with zero charge exactly from fuel four. The generated Wasm export
at index two returns i32 word 15 at every positive depth on any
two slots and any store. Only the failure flag is cleared. Yet
uniform address safety fails for the restricted addition handler.
:::
:::proof "nat-constant-run" (uses := "nat-generated-entry, nat-fragment-one-fuel, nat-uniform-incompatible")
Compute the source steps. Identify the symbolic row from the
actual declaration and reduce adaptation, host resolution and
depth-one Wasm execution in Lean. The immediate encoding of
seven is twice seven plus one. Flat execution covers other
depths, and the unused import permits the local addition test.
:::


## Core fragment examples with constructors and recursion
%%%
tag := "core-fragment-examples"
htmlSplit := .never
%%%

The two examples are written in final impure LCNF. Both discharge the static
premises of the {bpref "core-fragment-universal-preservation"}[Core fragment
theorem] for their own declaration group. The `optionPair` proof constructs
both input stores. The `listLength` theorem takes any related heap encoding
a finite list under the stated invocation conditions.

:::theorem "core-fragment-option-pair-preservation" (parent := "execution") (owner := "w6") (uses := "symbolic-module-validation, concrete-export-termination, return-post") (tags := "program-instance, retire-after-return") (lean := "FirBlueprint.Targets.CoreFragment.Examples.optionPairUniversalPreservation") (autoDeps := false)
The compiled `optionPair` export preserves the source return of the pair
`(7, 0)` on encoded `some 7` and `(0, 0)` on encoded `none`. For each
input, the theorem supplies a concrete entry store and argument word.
:::

:::proof "core-fragment-option-pair-preservation" (uses := "core-fragment-universal-preservation, core-fragment-all-object-fields")
Start with the empty related heap for `none`. For `some 7`, allocate a
constructor with a single tagged natural field, preserving the object-field
invariant. The case selects its branch, projects the payload in the
`some` branch and passes the chosen natural to the local pair builder.
The charged derivation reserves one pair allocation. Apply universal
preservation to each of the two runs.
:::

:::theorem "core-fragment-recursive-length-preservation" (parent := "execution") (owner := "w6") (uses := "symbolic-module-validation, core-fragment-all-object-fields, concrete-runtime-relation, concrete-export-termination, return-post") (tags := "program-instance, retire-after-return") (lean := "FirBlueprint.Targets.CoreFragment.Examples.recursiveLengthUniversalPreservation") (autoDeps := false)
For any finite encoded list of length $`n` in a related object-field heap,
the compiled `listLength` export preserves the source return of $`n`.
The input reference and word must be related, with the `Nat.add` provider
installed, the target failure channel clear and the heap cursor within the
address space. The execution charge is zero.
:::

:::proof "core-fragment-recursive-length-preservation" (uses := "core-fragment-universal-preservation, core-fragment-all-object-fields")
Induct on the list encoding to build the successful source derivation. The
empty case returns zero. The cons case projects the tail, calls the same
entry and adds one to the returned length. The related heap and address
space bound make the lengths fit as immediate naturals. Apply universal
preservation with the supplied object-field invariant and zero allocation
budget.
:::

The closed specialization
{name FirBlueprint.Targets.CoreFragment.Examples.recursiveLengthTwoUniversalPreservation}`recursiveLengthTwoUniversalPreservation`
constructs the related input for `[7, 5]` and proves that the export returns
`2`.

## Further selected programs

After the identity, the planned closed concrete instances develop the
{ref "compiler-proof"}[selected-program argument] through scalar control flow
choosing between two inputs, an observable constructor allocation or UTF-8
literal result, and the selected stored-compression export.
Each should use the production lower/adapt/resolve package and the same exact
ABI return postcondition. Each case must derive the concrete entry, arity and
operation facts its proof consumes; the identity's direct route already avoids
the general entry frame. A future target path or unexplained compiler invariant
is not a residual input condition. Existing symbolic export
theorems, concrete executable checks and retained local blocks supply different
parts of this work. They do not yet close these full concrete examples.

# Literal and case exports
%%%
tag := "small-export-examples"
%%%

The following two closed examples use the symbolic host/handle model. Their
source and target entry data are fixed and their compilation facts discharged.
Their result relation differs from the concrete-memory postcondition above.

:::definition "symbolic-related-post" (parent := "contracts") (uses := "machine_observation_projection, abi-kinds-and-carriers") (lean := "FirTalos.Correctness.RelatedPost") (autoDeps := false)
For a result ABI row, source observation, symbolic-handle-host store and Wasm
result list, `RelatedPost` holds when there exists a target observation equal
to `observeTarget` of that successful result/store, and `compareObservations`
returns `.related source target`. This uses the symbolic runtime host and its
observation decoder. It is distinct from source/source `ObservationRel` and
from the linear-memory witness in `RefinedReturnPost`.
:::

:::theorem "literal-export-example" (uses := "executable_evaluation, symbolic-related-post") (tags := "program-instance, retain-control") (lean := "FirTalos.Correctness.abiLiteralMain_exec_correct") (autoDeps := false)
For every source external implementation, the fixed literal program evaluates
to tagged 42 and its adapted `main` export terminates with the corresponding
`RelatedPost` at result kind `.tobject`. The source starts in the theorem's
fixed empty runtime and environment; the target starts in the module's initial
store with no arguments. This is a theorem about that concrete example, not a
universal input theorem or a claim about the concrete heap refinement.
:::

:::theorem "case-export-example" (uses := "executable_evaluation, case_selection_policy, symbolic-related-post") (tags := "program-instance, retain-control") (lean := "FirTalos.Correctness.abiCaseMain_exec_correct") (autoDeps := false)
The source constructs `Bool.true`, selects its true alternative and returns
tagged 1; the false alternative would return tagged 0. For every source
external implementation, this fixed program evaluates to `abiCaseTrueValue`, and its adapted `main` export terminates with the matching
`RelatedPost` at `.tobject`, from the fixed source and target entry data.
The theorem checks the selected alternative and the compiled branch execution;
it does not generalize to arbitrary constructor tables without their premises.
:::

These named results combine source evaluation with export termination. The
interpreter's `#guard` examples provide additional executable checks, with a
different evidential role. The retained theorems below are cited from accepted
source; they are not added as checked associations to this package.

# Follow the initializer through its actual states
%%%
tag := "worked-retained-initializer"
%%%

Let the caller's let destination be $`d` and the remaining code be $`k`. When
the call begins, the source saves its environment $`E`, join points $`J` and
continuation frames $`F_s`. The target has its own saved frame stack $`F_t`;
its local $`i` corresponds to source variable $`d`. Saving these components
lets each machine resume the same caller after the initializer returns.

The caller's invariant was established at a historical entry with runtime,
store and witness $`(r_h,S_h,w_h)`. The initializer begins later, at the current
$`(r_0,S_0,w_0)`. Its fresh region starts at the source heap cursor of $`r_0`,
which we call $`c`. This is the value of `r₀.nextLocation`. The proof keeps this
entry and cutoff throughout construction, even as the current runtime and
witness change. They provide the fixed reference point for the freshness
argument.

The newly allocated Array occupies source location $`c`. Write
$`\FirHeap{c}` for the source value referring to that location.
Its only element will be tagged zero, an immediate value with no owned heap
edge. An owned edge is a heap-reference field whose ownership the parent
retains; owned reachability follows those fields from a root. Thus the Array
has no older child that publication could reach. The proof will also preserve
closure of the whole fresh region, meaning that every owned edge from a parent
at or above $`c` stays at or above $`c`.

Let $`B` be the available concrete byte budget and $`\Delta` the allocation
cost of an Array with five slots. The following execution uses that allocation
once. Boxing the zero and pushing it into the empty Array require no additional
physical allocation. Assuming the related caller, cold cache, operation laws
and $`\Delta\le B`, the proof follows these states:

:::table +header
*
  * Source step count
  * Source computation
  * Target computation
*
  * 0: caller
  * The caller is at the let binding of the initializer to $`d`.
  * Generated lazy-call code and locals represent that caller; the export result kind is $`A`.
*
  * 2: callee entry
  * Staging saves the caller, then the cold initializer begins with an empty local environment. Cache and bind frames sit above $`F_s`.
  * The call and label continuation have been entered in three target steps. Construction is anchored at $`(r_0,S_0,w_0)`.
*
  * 8: allocation and boxing
  * Six body steps evaluate the literals, call and bind the empty Array, and box tagged zero. The Array is at $`c` with capacity five.
  * Allocation produces a witness mapping $`c` to a byte address $`a`; a word $`z` represents tagged zero.
*
  * 12: local return
  * Three push steps and one return finish the ten-step body. The Array contains one tagged zero, with cache and bind frames still pending.
  * The push stores $`z` in place. A physical result $`q` represents the Array under the produced witness and original construction scope.
*
  * 13: publication
  * The runtime caches $`\FirHeap{c}` and marks the returned graph persistent. The destination bind is still pending.
  * Seven target steps publish and reload the result. Caller locals and frames are already restored; the destination `local.set` remains pending.
*
  * 14: caller resumption
  * The bind installs the Array at $`d` and resumes $`k`, with the original joins and caller frames.
  * One `local.set` writes the corresponding target local. The caller's remaining budget is $`B-\Delta` and only $`d`'s old reuse fact is erased.
:::

The source runtime changes in two distinct ways. `Array.mkEmpty` and
`Array.push` append their arguments and results to the external trace, in that
order, while preserving the world. Publication then updates the cache and
persistence metadata; the destination bind updates the environment. Tracking
these changes separately lets the relation account for both effects and caller
restoration. The initializer's local return still has a continuation to run;
only the enclosing export's final return completes the successful evaluation.

## Source and target at four proof checkpoints

The panels show the symbolic states obtained by this proof family. A drawn
token $`\ell` represents any tracked caller token, when one exists. Source
locations and target byte addresses have separate axes. In each phase,
$`q` represents the returned Array and $`z` its tagged element; the subscript
identifies the checkpoint. The witnesses and addresses are derived at those
checkpoints, while both entry anchors, $`c` and the export ABI $`A` stay fixed.

At **step 2**, the machines have saved the cache and bind continuations and
entered the callee. The target entry segment has three steps. The fresh Array
has not yet been allocated.

```diagram
FirBlueprint.RetainedInitializerScene.entered
```

At **step 12**, the ten source body steps have produced the singleton and its
represented target result. The body has a finite target path, whose length
$`T` the proof derives. The local-return relation still remembers the original
construction region and the suspended caller.

```diagram
FirBlueprint.RetainedInitializerScene.returned
```

At **step 13**, publication has restored the target caller's locals and frames
and reloaded the Array result. The source still has the callee environment and
joins, followed by the bind frame carrying $`d,k,E,J`. This asymmetry is why
publication and caller resumption have separate statements. The relation at
$`A` and fresh-region closure hold at this checkpoint.

```diagram
FirBlueprint.RetainedInitializerScene.published
```

At **step 14**, the source installs $`\FirHeap{c}` at $`d` and
restores the caller's joins and frames. The target writes local $`i` and keeps
its already restored frames. We now have a validated caller ready to continue.

```diagram
FirBlueprint.RetainedInitializerScene.resumed
```

# The common assumptions of the two local theorems
%%%
tag := "retained-local-assumptions"
%%%

These are families of executions of the same captured initializer,
`RetainedRC2.initializer` in `RetainedRC2.program`. The compiled package $`M`,
source external implementation $`\varepsilon` and original export ABI $`A`
are fixed. The supported caller is arbitrary: its function and compilation
context, active result kind, expected result, labels, historical entry,
current states, environment, target locals and code may vary. So may its reuse
facts $`F`, budget $`B`, let destination $`d` and continuation $`k`.

The first assumption is a related, validated caller at precisely this let
binding. Its source let value is the initializer applied to no arguments.
The relation connects the actual caller function to its compiled and adapted
code, accounts for the saved frames, and carries agreement with the original
root result kind $`A`. The active-result equality is retained even though the
initializer itself returns an object. The cache is cold: the initializer's
entry is absent from the source globals.

Next come the operation laws. The source contract specifies empty-Array
allocation and pushing a tagged element into a fresh empty receiver with spare
capacity. Its uniform laws are specialized here to capacity five and payload
zero. The concrete host must implement those operations at the representations
that the proof encounters. For allocation, its empty handler must satisfy the
handler equation at $`S_0,w_0` for every related capacity-five request. For push,
the law ranges over every concrete runtime and witness related to the source runtime after
empty allocation, every mapped address of $`c`, every word representing tagged
zero, and every request with the exact `Array.push` name and arguments. It then
provides the in-place handler equation. This quantification is needed because
the allocation proof produces a representation; the push must work at whichever
related representation is produced.

Finally, the concrete allocation must fit: $`\Delta\le B`. This is a physical
resource assumption, since the source semantic heap is unbounded. The code
uses no further allocation in boxing or in this push branch, so the remaining
budget is $`B-\Delta`.

These assumptions describe the starting caller and operation behavior. The
proof derives the source execution, target paths, callee support, generated
cache and continuation facts, the five local binding-kind facts, and the
post-body construction scope. A general current-step admission law is not a
premise of this local derivation.

The caller relation is
{name FirTalos.Concrete.ConcreteStructuredValidatedCodeOutcome}`ConcreteStructuredValidatedCodeOutcome`;
its root agreement is
{name FirTalos.Concrete.ConcreteStructuredValidationAgreesAtRoot}`ConcreteStructuredValidationAgreesAtRoot`.
The source operation laws form `FreshArrayExternalContract`, and $`\Delta`
is {InlineLean.lean}`Fir.Wasm.Concrete.residentArrayAllocationBytes 5`.
The concrete handler laws concern the installed host, whose replacement by
resident code requires its own implementation refinement.

# Publication and caller resumption are separate conclusions
%%%
tag := "retained-publication-and-resumption"
%%%

We can now state what the two theorems prove. In both, the assumptions above
range over every supported caller and related initial pair
$`\sigma_0,\tau_0`. Here these are the caller states at the initializer let,
before staging, rather than the enclosing export's entry states. The statements derive the execution from those starting
data. The source path lengths are exact; the target lengths, intermediate
states and final witnesses are obtained by the proof.

## Publication after thirteen source steps

Write $`h(\sigma)` for the source heap in state $`\sigma` and
$`\FirClosed{c}{h}` for closure of the whole region at or above $`c`:
every owned edge from a parent in that region has its child there too. The
publication theorem gives

$$`\begin{aligned}
&\exists m,\sigma_{13},\tau_{13},w_{13},\quad
  \sigma_0\FirSourceSteps{13}\sigma_{13}\\
&\quad\land\ \tau_0\FirTargetSteps{M}{m}\tau_{13}\\
&\quad\land\ \FirRooted{A}{w_{13}}(\sigma_{13},\tau_{13})\\
&\quad\land\ \FirClosed{c}{h(\sigma_{13})}.
\end{aligned}`

The relation says that publication has re-established the execution invariant
at the export's original result kind. Region closure supplies the heap
separation used to protect the suspended caller. Together these are enough to
continue the compiler argument beyond local Array construction.

The constructed endpoint also identifies the cached value as
$`\FirHeap{c}`. Its source bind is still pending, while the target
has already restored caller locals and frames and has its destination
`local.set` left to execute. These descriptions follow from the endpoint built
in the proof. The displayed public conclusion consists of the paths, rooted
relation and whole-region closure.

## Caller resumption after fourteen source steps

One more source bind and one target local write complete the return to the
caller. Under the same assumptions, the companion theorem provides

$$`\begin{aligned}
&\exists m,\sigma_{14},\tau_{14},w_{14},\quad
  \sigma_0\FirSourceSteps{14}\sigma_{14}\\
&\quad\land\ \tau_0\FirTargetSteps{M}{m}\tau_{14}\\
&\quad\land\ \FirRooted{A}{w_{14}}(\sigma_{14},\tau_{14}).
\end{aligned}`

It also restores a validated caller with the following state. Let $`r_{\mathrm{pub}}`
be the runtime after `Array.push`, with the initializer global set to
$`\FirHeap{c}`. This is its source runtime. The caller's environment is
$`E[d\mapsto\FirHeap{c}]`, its current code is $`k`, its budget is
$`B-\Delta`, and its reuse facts are $`F` with only the old fact for $`d` erased.
The source joins and continuation frames are exactly the initial caller's
$`J,F_s`, and the target frame stack is exactly $`F_t`. The historical entry,
caller context and function, labels, active ABI and expected result are retained.
The proof supplies a new validated-code relation for these updated indices and
agreement at the original root ABI $`A`.

This additional conclusion is what lets the caller's next operation use its
restored invariant. The fourteen-step statement exposes caller validation and
frame restoration; it has no separate final region-closure conjunct. The
thirteen-step theorem is the statement that explicitly preserves that closure.

The two results are
[`rootedLet_publishesAtBind`](https://github.com/ejgallego/lean-fir/blob/f6850d79ff5a530ffa8bacbf804b6dfe95969912/integration/talos/retained-initializer/RetainedArrayCalls.lean#L1016)
and
[`rootedLet_publishes_and_resumesCaller`](https://github.com/ejgallego/lean-fir/blob/f6850d79ff5a530ffa8bacbf804b6dfe95969912/integration/talos/retained-initializer/RetainedArrayCalls.lean#L1100).
The closure predicate is
{name FirTalos.Concrete.HeapRegionClosed}`HeapRegionClosed`; the erased fact uses
{name Fir.Wasm.eraseReuseCapacityFact}`eraseReuseCapacityFact`.
The cited accepted sources at `f6850d79f` provide the local theorem evidence
here; this chapter adds no association or fresh
initializer proof build.

These are local block-preservation results with the same rooted endpoints
used by the compiler simulation. They construct the source and target paths
without assuming uniform current-step admission for the intermediate block.
A following caller segment can start from the validated relation derived at
step fourteen, with its produced witness and remaining budget. The current
uniform dispatcher's {bpref "lazy-miss-boundary"}[cold-miss boundary] still
excludes `.object` and `.tobject` results. This proved heap-return block does
not remove that restriction or establish admission for every intermediate
outcome; {bpref "heap-miss-closure"}[] is the general obligation.

# Why fresh-region separation preserves the caller
%%%
tag := "retained-fresh-separation"
%%%

When the initializer returns, publication marks the returned Array and its
owned graph persistent. The suspended caller may still hold a reuse token for
an older cell. Its saved facts require that cell to remain ordinary, so the
cell must be outside the graph being marked. Fresh allocation gives us a way
to establish this separation.

Recall that $`c` is the source heap cursor at initializer entry. The saved
token's representation can be transported from the historical caller witness
to the initializer-entry witness $`w_0`. The related entry heap at $`r_0`
then places its source location
$`\ell` below $`c`. At entry, all existing source heap cells lie below $`c`, so the region at or
above $`c` is empty. The initializer allocates its Array at $`c`, and its only
stored element is tagged zero. This element has no heap reference to follow.
The local operation proofs establish and preserve whole-region closure at
the original cutoff: every owned edge from a parent at or above $`c` stays in
that region. Allocation and the in-place push preserve this edge condition. Starting at the returned root, every location $`j` reached through
owned edges is at or above $`c`. Thus a tracked cell and a location in the
returned graph satisfy

$$`\ell<c\le j.`

To state the consequence for all of the caller's tokens, let $`\mathcal T(F,E)`
be its tracked source locations. A location belongs to this set when some
variable in environment $`E` contains a reuse token naming it and that variable
has a retained-capacity fact in $`F`. Let $`\FirOwnedReach{h}{v}` be
the locations reached from value $`v` in source heap $`h` by following owned
heap-reference fields, including the root itself. Sharing and cycles are
allowed; immediate tagged data contributes no edge. For the publication heap
$`h`, the proof gives

$$`\begin{aligned}
\mathcal T(F,E)&\subseteq\{\ell\mid\ell<c\},\\
\FirOwnedReach{h}{\FirHeap{c}}
&\subseteq\{j\mid c\le j\},\\
\mathcal T(F,E)\cap\FirOwnedReach{h}{\FirHeap{c}}
&=\varnothing.
\end{aligned}`

Publication can therefore make the fresh graph persistent without changing the
persistence of any tracked cell. This is the fact needed to carry the caller's
ordinary-token facts through the operation. Together with representation and
capacity transport, it lets the proof restore the caller's retained facts.

The heap argument maintains a stronger property than disjointness of these two
sets. The whole region above $`c` is closed: an owned edge from any parent in
that region has its child in the same region. From this edge condition, an
induction along an owned path proves the second inclusion. The thirteen-step
publication theorem preserves this whole-region closure. Disjointness is its
caller-facing consequence.

Keeping the original cutoff is essential. If we replaced $`c` with the cursor
after allocation, the returned root would lie below the new cutoff. We would
lose the bound that separates its graph from the caller's tracked cells. The
current witness may evolve as the target allocates and returns, but the saved
caller anchor and initializer-entry anchor stay fixed throughout the argument.
This allows each new representation to be related back to the same separation
claim.

## The exact tracked set in Lean

The tracked set uses two partial lookups. Write $`\operatorname{cap}_F(x)=b`
when {name Fir.Wasm.findReuseCapacityEvidence?}`findReuseCapacityEvidence?`
returns `some (.retainedAtLeast b)` for variable $`x`; write
$`\operatorname{tok}_E(x)=\ell` when environment lookup returns
`some (.reuseToken (some ℓ))`. Then

$$`\begin{aligned}
\mathcal T(F,E)=\{\ell\mid{}&\exists x,b,\quad\operatorname{cap}_F(x)=b\\
&\land\ \operatorname{tok}_E(x)=\ell\}.
\end{aligned}`

The capacity lookup supplies evidence about a tracked variable; the related-state invariant
certifies that the corresponding concrete allocation has the required room. The reachability set
is {name Fir.LeanIR.Impure.Reachable}`Reachable` from the singleton root list.
{name FirTalos.Concrete.ReuseTokenPublicationDisjoint}`ReuseTokenPublicationDisjoint`
is the disjointness predicate, and {bpref "fresh-publication-separation"}[]
provides the separation and caller transport used here. The
{ref "heap-caller-invariant"}[heap and caller chapter] develops these relations
for general fresh constructions.

# How the initializer proof composes its local steps
%%%
tag := "retained-step-composition"
%%%

The uniform argument above takes a current-step admission law as an input.
For the initializer, the proof instead follows the actual code and derives
each segment from local operation laws. This gives a concrete instance of the
same preservation idea without using general admission as a premise.

First the source stages the lazy call. It saves the validated caller and the
continuations needed to cache and bind the result. This is one source step and
no target step: the target is already at the generated lazy-call code. Entering
the cold initializer then takes one source step and three target steps. The
compilation facts identify the five local binding kinds in this actual body,
so subsequent operations use the ABI information they need.

The body begins by evaluating its literals, allocating an empty Array and
boxing zero. These take six source steps. The empty handler law supplies the
target allocation, after which the produced witness represents the source Array
at $`c`. The next three source steps stage, call and bind the in-place push.
The push handler law works at the representation produced by allocation and
stores tagged zero without allocating a second block. One return step completes
the ten-step body. The local proofs compose the corresponding target segments
and retain the fresh-region invariant at the original initializer entry.

Publication consumes that local return and the saved lazy-call frame. It takes
one source step and seven target steps, re-establishing the rooted relation and
preserving region closure. The target caller's frames have now been restored,
while the source bind remains pending. The companion proof executes that bind
and the target's destination `local.set`, then restores validation of the caller
under the updated environment, cache, facts and budget. The source counts are
therefore

$$`1+1+10+1=13,\qquad 13+1=14.`

The target paths are concatenated with their derived lengths; their total count
is existential in each theorem. The construction retains $`A` from the original
export throughout entry, Array return, publication and caller resumption.

The source composition uses
[`stageFreshLazyAtRoot`](https://github.com/ejgallego/lean-fir/blob/f6850d79ff5a530ffa8bacbf804b6dfe95969912/integration/talos/FirTalos/ConcreteFreshLazyFrame.lean#L58)
and
[`enter`](https://github.com/ejgallego/lean-fir/blob/f6850d79ff5a530ffa8bacbf804b6dfe95969912/integration/talos/FirTalos/ConcreteFreshLazyFrame.lean#L109)
for staging and entry;
[`initializer_bindingKinds`](https://github.com/ejgallego/lean-fir/blob/f6850d79ff5a530ffa8bacbf804b6dfe95969912/integration/talos/retained-initializer/RetainedArrayCalls.lean#L440)
derives the local ABI facts.
[`literals_mkEmpty_box`](https://github.com/ejgallego/lean-fir/blob/f6850d79ff5a530ffa8bacbf804b6dfe95969912/integration/talos/retained-initializer/RetainedArrayCalls.lean#L545),
[`push_stage_call_bind`](https://github.com/ejgallego/lean-fir/blob/f6850d79ff5a530ffa8bacbf804b6dfe95969912/integration/talos/retained-initializer/RetainedArrayCalls.lean#L303)
and
[`body_returns`](https://github.com/ejgallego/lean-fir/blob/f6850d79ff5a530ffa8bacbf804b6dfe95969912/integration/talos/retained-initializer/RetainedArrayCalls.lean#L621)
compose the body;
[`publish`](https://github.com/ejgallego/lean-fir/blob/f6850d79ff5a530ffa8bacbf804b6dfe95969912/integration/talos/FirTalos/ConcreteFreshLazyFrame.lean#L199)
returns it to the rooted caller. These references identify the proof steps
behind the execution just described.

The accepted saved-caller successor, described in the
{ref "heap-caller-invariant"}[heap/caller account], replaces the lifted push block
in the thirteen-step publication proof
with intermediate states preserving the same saved caller and construction
scope. The fourteen-step resumption theorem still uses its legacy
`validatedLet` route; its conclusion is unchanged and has no separate closure
conjunct.
