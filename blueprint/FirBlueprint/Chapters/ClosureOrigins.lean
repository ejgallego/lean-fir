import Verso
import VersoManual
import VersoBlueprint
import FirBlueprint.Notation
import FirBlueprint.Targets.OriginValidationHost

open Verso.Genre Verso.Genre.Manual Informal

#doc (Manual) "Where live closures come from" =>
%%%
tag := "closure-origins"
%%%

A dispatch table can omit a function only if doing so leaves every relevant
call covered. Consider a closure read just before a call. How do we know
that its target is in the table? Follow its payload back through the source
execution. There are three possible sources. Code can partially apply a function, the entry itself
can receive too few arguments, and the host can respond to a request.

# From syntax to a heap invariant
%%%
tag := "closure-origin-invariant"
%%%

:::definition "closure-origin-payload" (parent := "execution") (uses := "source-runtime-model") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ClosureRule, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ClosureHeap, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ClosureOrigin") (autoDeps := false)
At each location, consider only the cell returned by lookup. A heap satisfies
a payload rule if every live closure in such a cell satisfies it. The origin
rule asks that the stored name resolve in the program, that its stored arity
agree with the declaration, that the captured argument count be strictly
smaller, and that the name occur in the selected names.
:::

:::definition "closure-origin-control" (parent := "execution") (uses := "machine_configuration_tuple") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.LetOrigin, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.CodeOrigin, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.AltOrigin, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ProgramOrigin") (autoDeps := false)
Each explicit partial application must name a selected function. A named
call has the same obligation when it supplies too few arguments. Check the
body of every declaration reached by lookup, descending into continuations,
join bodies and every case alternative.
:::

:::definition "closure-origin-sites" (parent := "execution") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapSite, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.originNames, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapCoverage") (autoDeps := false)
A partial application site is a syntactic occurrence of a PAP in a declaration
body, including in a join or case arm. A filter must include the name at every
such site. Without a filter we take the declaration names and require no scan.
:::

:::theorem "closure-origin-coverage" (parent := "execution") (uses := "closure-origin-control, closure-origin-sites") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.programOrigin_of_coverage") (autoDeps := false)
For a program accepted by the Wasm support check, coverage of the partial
application sites suffices for the program origin condition.
:::

:::proof "closure-origin-coverage"
Descend through the supported code. The support check supplies full arity
at each direct call. At each PAP, use the filter hypothesis if present.
Otherwise successful declaration lookup puts its name in the program.
:::

:::definition "closure-origin-state" (parent := "execution") (uses := "closure-origin-payload, closure-origin-control, machine_configuration_tuple, machine_core_result") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.JoinOrigins, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.FrameOrigin, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ControlOrigin, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.StateOrigin, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ResultOrigin") (autoDeps := false)
A state carries its program, the heap origin property and coverage for
its control, saved joins and frames. A core result must preserve the state
condition on a successor or on a state waiting for a host response.
:::

:::theorem "closure-origin-core" (parent := "execution") (uses := "closure-origin-state, core_step_function") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.coreStep_origin") (autoDeps := false)
Given program origin, each core inspection of a state satisfying the
invariant produces a result satisfying the result condition.
:::

:::proof "closure-origin-core"
Split on the control. A fresh partial application records the declaration
arity. Extending an existing closure below arity keeps its name and leaves
a strict prefix. Lookup and heap update lemmas preserve the rule through
reference counting, reset and reuse. Joins and returns restore covered code.
:::

:::definition "closure-origin-host" (parent := "execution") (uses := "external_request_protocol") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NoClosureInjection") (autoDeps := false)
Every live closure payload in the response heap must have occurred in
a live cell before the request. The location may change. The condition places
no restriction on the creation of other kinds of objects.
:::

:::theorem "closure-origin-path" (parent := "execution") (uses := "closure-origin-state, closure-origin-host, finite_machine_steps") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.origin_along_steps") (autoDeps := false)
Every finite machine path preserves the state invariant when the program
has origin coverage and the external specification forbids closure injection.
:::

:::proof "closure-origin-path" (uses := "closure-origin-core, external_resumption")
Iterate the core result. At an external step, transfer the rule from the
old live payload to the returned one before resuming the saved control.
:::

:::theorem "closure-origin-reachable" (parent := "execution") (uses := "closure-origin-state, closure-origin-host, named-source-entry, finite_machine_steps") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.reachable_closure_candidate") (autoDeps := false)
Start with no live closures and enough arguments for the entry declaration.
Assume program origin and a host that forbids closure injection. Use either
all declarations or the declarations filtered by the covered names. At the end
of any executable prefix, each live closure resolves to a member of that table
with the recorded arity and a strict prefix of captured arguments.
:::

:::proof "closure-origin-reachable" (uses := "closure-origin-core, external_resumption")
Establish the initial state condition and iterate it along the executable
steps. Use the resulting heap rule at the given location. The lookup witness
is a program member and its name passes the filter when one is present.
:::

:::theorem "closure-origin-validated" (parent := "execution") (uses := "closure-origin-sites, closure-origin-host, named-source-entry, finite_machine_steps") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.validated_closure_candidate") (autoDeps := false)
For an accepted program starting with an empty heap, the same candidate
conclusion holds with just site coverage for the chosen filter, sufficient
entry arguments and a host that forbids injection.
:::

:::proof "closure-origin-validated" (uses := "closure-origin-coverage, closure-origin-reachable")
Derive program origin from acceptance and site coverage, then use the
executable prefix theorem with the empty initial heap.
:::

# The validation host
%%%
tag := "closure-origin-validation-host"
%%%

:::definition "closure-origin-preservation" (parent := "execution") (uses := "closure-origin-payload, external_request_protocol") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PreservesClosures") (autoDeps := false)
A handler preserves closure properties if, for every rule on payloads, the
rule transfers from the request heap to the heap of every successful response.
:::

:::theorem "closure-origin-allowlist" (parent := "execution") (uses := "closure-origin-preservation") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.validation_preserves") (autoDeps := false)
The FIR validation host preserves every closure property across all its
direct handlers and its fixed-width dispatch table.
:::

:::proof "closure-origin-allowlist"
For arithmetic, check the heap effects of decoding and allocation. For a
shared array, account for the references retained during the copy. For an
in-place update, the new cell holds an array. Neither operation creates a
closure payload. Apply the corresponding facts at each branch of the actual
dispatch function and at every entry in its named table.
:::

:::theorem "closure-origin-no-injection" (parent := "execution") (uses := "closure-origin-host") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.validation_noInjection") (autoDeps := false)
Every live closure returned by the validation host was already live
somewhere in the request heap.
:::

:::proof "closure-origin-no-injection" (uses := "closure-origin-allowlist")
Choose the rule that a payload occurs in a live cell of the original
heap. The input satisfies it by construction, so the response does too.
:::

:::theorem "closure-origin-validation-run" (parent := "execution") (uses := "closure-origin-sites, named-source-entry, finite_machine_steps") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.validation_closure_candidate") (autoDeps := false)
For any executable prefix using the FIR validation host, every live closure
selects a declaration with the right arity and a strict capture prefix.
The program must be supported, the entry sufficiently applied, the initial
heap empty and the chosen table either complete or filtered by names
covering the partial application sites.
:::

:::proof "closure-origin-validation-run" (uses := "closure-origin-validated, closure-origin-no-injection")
Instantiate the candidate theorem with the validation host and its
proved response property.
:::

This supplies the membership part of the {bpref "closure-call-closure"}[closed
ingress question] for the executions just described. It leaves two separate
issues. A particular pruning algorithm must justify its site coverage, and
a saturated call must meet the dispatcher's calling convention. Membership
alone says nothing about the types of its arguments.
