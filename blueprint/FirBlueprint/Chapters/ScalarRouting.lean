import Verso
import VersoManual
import VersoBlueprint
import FirBlueprint.Targets.ScalarRouting.Route
import FirBlueprint.Targets.ScalarRouting.Remember
import FirBlueprint.Targets.ScalarRouting.Observations
import FirBlueprint.Targets.ScalarRouting.Visible
import FirBlueprint.Targets.Relay
import FirBlueprint.Notation

open Verso.Genre Verso.Genre.Manual Informal
open Verso.Genre.Manual.InlineLean

#doc (Manual) "Simulating recursion without assuming termination" =>
%%%
tag := "scalar-routing"
%%%

In *scalar routing*, a program selects, passes and returns values
from its inputs. It can call itself forever. Consider
`routeOrSpin go again x y` with two Boolean flags. When `go` is false
it returns `x`. Otherwise it calls
`routeOrSpin again again y x`.
The swap makes the order of arguments observable. With both flags set, the
two words exchange places on every call and no caller ever gets a reply.

What prevents Wasm from standing still while the source runs forever?
In the {bpref "ranked-trace-simulation"}[forward simulation] each source
step matches a finite, possibly empty sequence of target steps. Whenever
the target stands still, a natural-number rank must decrease. It may rise
again once the target moves. So any infinite source execution forces
infinitely many target steps.

The same {bpref "scalar-visible-execution"}[forward simulation] also
handles calls to a host that supplies fresh words and changes the world.
For scalar routing every call stays inside the program. We can then
prove a stronger {bpref "scalar-routing-correct"}[corollary] relating
the two runners in both directions.

:::author "scalar" (name := "FIR scalar proof lane")
:::

# Which programs and inputs?

:::definition "scalar-routing-entry" (owner := "scalar") (parent := "contracts") (uses := "lcnf_phase_program, abi-kinds-and-carriers, named-entry-stackencoder") (lean := "Fir.Scalar.eligible, Fir.Scalar.compile, Fir.Scalar.Image.run?") (autoDeps := false)
`eligible` selects a positive-arity code entry with a result kind. A
body may return a variable, branch via `cases` or bind the result of a
saturated internal call with at least one argument. This test visits every
body, including the code after each call. It requires scalar kinds wherever
parameter and result kinds are available. Declarations may be recursive.
An external declaration may be present. A call to it anywhere in a
body fails this check, even on a branch the entry never takes.

`compile` also requires
{bpref "unified-compilation-equations"}[checked compilation] to succeed.
This checks well-formedness, including byte discriminators for scalar
routing, and performs lowering, adaptation and import resolution. The
artifact fixes the module, export index and ABI signature. For a fresh
invocation, `run?` uses the
{bpref "named-entry-stackencoder"}[stack encoder] and calls the Talos
interpreter. Failure to encode gives `none` before any target step.
:::

:::definition "scalar-routing-agreement" (owner := "scalar") (parent := "contracts") (uses := "scalar-routing-entry, source-fuel-runner, return-post") (lean := "Fir.Scalar.Answer, Fir.Scalar.Settles, Fir.Scalar.Agreement") (autoDeps := false)
Run the {bpref "source-fuel-runner"}[source interpreter] from its empty
runtime with external calls rejected. Start Wasm with its initial store
for the chosen provider. `Agreement` allows three outcomes.

* Both runners return. One input position supplies the result kind, the
  source value and the exact bits of the single returned Wasm value.
* The source has no matching alternative and reports `invalidCases`.
  Wasm traps at `unreachable`.
* The source exhausts every fuel budget and Wasm exhausts every gas budget.

In each finite case both results stabilize. From its own threshold onward
each runner gives the specified answer. At smaller budgets it either gives that
answer or exhausts. The final store is the initial one. The source trace is
empty and its world is zero.
:::

:::definition "scalar-routing-loop" (owner := "scalar") (parent := "contracts") (uses := "scalar-routing-entry, structured-target-step, finite-transition-path, source-fuel-runner") (lean := "Fir.Scalar.LinkedAt, Fir.Scalar.Tracks, Fir.Scalar.Loop") (autoDeps := false)
A matched loop has one infinite source execution and one infinite
{bpref "structured-target-step"}[structured Wasm execution]. The first
source step enters the selected declaration. From there, a nondecreasing
unbounded function $`k` chooses a target position for each source state.
`Tracks` links each state $`i` to the target at its cut $`k(i)`, starting
at target position zero. All cuts share the export result kind and the
refinement witness. At a staged named call the next target step enters
the generated function. `Loop` also rules out any finite path to a halted
state with an empty stack and gives exhaustion at every gas budget.
:::

A caller may also get a reply in the middle of an infinite execution.
{name Fir.Scalar.Tracks.call}`Tracks.call` follows that particular call on
the same path. Its frame stays in place until the reply. The machine pops
the frame and writes the saved result slot by the cut for the resumed
caller. {name Fir.Scalar.Tracks.beforeStage}`Tracks.beforeStage` places a
subsequent staged call strictly later.

# What the compiler preserves

:::corollary "scalar-routing-correct" (owner := "scalar") (parent := "execution") (uses := "scalar-routing-agreement, scalar-routing-loop, semantic-value-at-abi") (lean := "Fir.Scalar.compile_correct, Fir.Scalar.Artifact.exhaustion, Fir.Scalar.Fragment.preserves") (autoDeps := false)
Suppose `eligible p e` holds and `checkUnifiedCompilation p` succeeds.
`compile_correct` gives one artifact containing that compilation, chosen
before the arguments. For every vector outside the selected
{bpref "semantic-value-at-abi"}[ABI], the wrapper rejects it for every
provider and gas budget. For every vector inside the ABI, the two runners
agree for every provider.

Fix any artifact and provider. If `run?` gives `some .OutOfFuel` at
every gas budget, `exhaustion` supplies a matched loop. For every fixed
bound, all sufficiently late reachable target states have more call
frames than the bound. Block and loop labels do not count as calls.
:::

:::proof "scalar-routing-correct" (uses := "scalar-visible-execution, source-run-prefix, physical-argument-row")
Apply the {bpref "scalar-visible-execution"}[simulation for visible calls]
to the generated export. Each reachable call names an internal body, so
there is no pending import and no reply condition to discharge. Before the
first host reply the store equals the entry store. For scalar routing
this holds at every cut, including the last one before a missing case.

Each call passes scalars drawn from the original inputs. Check the body
assuming the same property of its callees and check each continuation for
every permitted reply. This covers recursive calls. At a return the
{bpref "physical-argument-row"}[argument order] identifies the source
position and the returned bits. At a missing case the matched prefix
leads to the generated trap. Determinism and stability at larger budgets
then let us reflect target answers back to the source.

On an infinite run, {name Fir.Scalar.Fragment.preserves}`Fragment.preserves`
uses the same cuts on the same target path. A chain of calls never
returns. Each such call adds a frame that persists along the path.
The structured machine is deterministic, so the same lower bound on
depth holds for every state reachable at that step count.
:::

Can a finite test certify such a run? Seeing the same call twice is
insufficient. A caller can make two identical calls in succession,
get both replies and return. Start the first call with no saved callers
to check that it reaches the second one before returning.

:::definition "scalar-routing-cycle" (owner := "scalar") (parent := "contracts") (uses := "source-fuel-runner") (lean := "Fir.Scalar.cycleAt") (autoDeps := false)
`cycleAt p e xs i j` finds a staged call after $`i` source steps from
entry `e` on inputs `xs`. Starting that call in isolation reaches a call
with the same name and arguments after $`j+1` steps. The two stacks may
differ.
:::

:::corollary "scalar-routing-divergence-certificate" (owner := "scalar") (parent := "execution") (uses := "scalar-routing-entry, scalar-routing-cycle, semantic-value-at-abi") (lean := "Fir.Scalar.Artifact.exhaustion_iff") (autoDeps := false)
For a scalar routing artifact, fix any provider and argument vector.
The wrapper gives `some .OutOfFuel` for every gas budget exactly when
the vector fits the ABI and there exist $`i,j` for which `cycleAt`
returns true. A vector outside the ABI is rejected even if the source
alone can repeat a call.
:::

:::proof "scalar-routing-divergence-certificate" (uses := "scalar-routing-correct, source-run-prefix")
From exhaustion, {bpref "scalar-routing-correct"}[the simulation theorem]
gives a matched loop and a successful encoding. Along the chain of
pending calls, every argument comes from the original inputs. There are
only finitely many function names and each has fixed arity. Two pending
calls must therefore agree on the name and all arguments. The earlier
call reaches the later one without inspecting its callers, so the same
segment runs in isolation.

Conversely, replay the {bpref "source-run-prefix"}[executable prefix]
witnessed by the certificate under each new stack of saved callers.
This yields arbitrarily long source executions. For ABI inputs, runner
agreement then gives exhaustion at every target budget.
:::

# What does a pass proof need?

A pass proof describes executions by {bpref "finite_machine_steps"}[finite
steps] and {bpref "unbounded_finite_execution"}[divergence]. Can a client
use those observations without choosing a source interpreter budget?

:::definition "scalar-observations" (owner := "scalar") (parent := "contracts") (uses := "scalar-routing-agreement, finite_machine_steps, unbounded_finite_execution") (lean := "Fir.Scalar.ForwardObservations, Fir.Scalar.ObservationAgreement") (autoDeps := false)
The forward direction asks for two things. Each finite source observation,
including a missing case, has a matching target answer at some budget.
If the source diverges, the target exhausts every budget.

Full agreement also goes back from each answer to the source. Every
non-exhausted target result, even at very small budgets, must match a
source observation. Exhaustion at every budget must imply divergence.
:::

:::theorem "scalar-forward-observations" (owner := "scalar") (parent := "execution") (uses := "scalar-observations, scalar-routing-entry, semantic-value-at-abi") (lean := "Fir.Scalar.agreement_iff_forward, Fir.Scalar.observations_iff_forward") (autoDeps := false)
Fix a validated scalar routing entry, an image with its signature, a typed
input, a source protocol and a target provider. The two forward obligations are
equivalent both to {bpref "scalar-routing-agreement"}[runner agreement]
and to full agreement on relational observations. The image need not come
from the compiler.
:::

:::proof "scalar-forward-observations" (uses := "source-run-fuel-threshold, named-entry-readback")
No reachable source state asks the provider for a reply. Every step
stays inside the machine or finishes, including a missing case.
{name Fir.Scalar.Entry.evaluates_iff}`Entry.evaluates_iff` transfers a
finite observation to and from the runner.
{name Fir.Scalar.Entry.diverges_iff}`Entry.diverges_iff` transfers every
finite prefix with its exact endpoint.

If there is a source answer, choose the target answer supplied by the
forward obligation. Fuel monotonicity on each machine fixes its answer
at every budget where it finishes. The {bpref "named-entry-readback"}[scalar
readback] fixes the semantic value of the result bits. A trap can only
match the missing case. Otherwise the source exhausts every budget,
and the second obligation forces the same behavior on the target.
:::

:::corollary "scalar-compiled-observations" (owner := "scalar") (parent := "execution") (uses := "scalar-observations, scalar-routing-entry, semantic-value-at-abi") (lean := "Fir.Scalar.compile_observations") (autoDeps := false)
Successful checked compilation of an eligible program fixes one export
before the input, protocol and provider. It rejects every off-ABI vector
and gives full agreement on every typed input.
:::

:::proof "scalar-compiled-observations" (uses := "scalar-routing-correct, scalar-forward-observations")
Use the export and rejection result from
{bpref "scalar-routing-correct"}[compiler correctness]. On typed vectors
apply the {bpref "scalar-forward-observations"}[two equivalences] to the
same image. This argument uses no cycle certificate.
:::

# Two captured programs

Both controls use {name Fir.Scalar.certified}`certified`. Each derives
compilation by {bpref "unified-source-acceptance"}[source acceptance]
from the stronger {bpref "unified-program"}[program check]. Each
invocation starts in the chosen provider's initial store.

:::theorem "scalar-route-or-spin" (owner := "scalar") (parent := "execution") (tags := "program-instance, retain-control") (uses := "scalar-routing-loop, source-fuel-runner") (lean := "Fir.Scalar.Examples.Route.verified") (autoDeps := false)
The captured `routeOrSpin` uses export zero for all word pairs
$`x,y` and every provider. With first flag zero it returns $`x` for
any second byte. With flags `1, 0` it calls with the words swapped, binds
$`y` in slot four of the restored caller and returns $`y`. With `1, 1` it
runs forever. At each depth the target enters the same function with the
two words in alternating order.
:::

:::proof "scalar-route-or-spin" (uses := "unified-source-acceptance, named-entry-prepare, source-run-prefix, scalar-routing-cycle")
Evaluate the two finite source paths. Read the argument slots at entry
and the saved locals after the reply. On the infinite arm two exchanges
recover the request in six steps. Induction on call depth identifies both
words at every subsequent entry.
:::

:::theorem "scalar-remember" (owner := "scalar") (parent := "execution") (tags := "program-instance, retain-control") (uses := "scalar-routing-loop, source-fuel-runner") (lean := "Fir.Scalar.Examples.Remember.verified") (autoDeps := false)
One export of `remember` works for all word pairs $`x,y` and every
provider. With first flag zero, `testFlag` returns the second byte. The
caller keeps $`x,y` in slots two and three and receives the byte in slot
four. Zero selects $`y` and one selects $`x`. Bytes 2 through 255 give a
missing case after the reply. With first flag one, every second byte gives
a matched loop.
:::

:::proof "scalar-remember" (uses := "unified-source-acceptance, named-entry-prepare, source-run-prefix, scalar-routing-cycle")
Check the helper's reply at its byte ABI and resume the word-returning
caller. For a missing case, follow the continuation for eight structured
steps after the slot write to reach `unreachable`. For a loop, the
helper's request recurs after three steps in isolation.
:::

Zero and one encode false and true. Other byte values test the captured
ABI. The theorem starts at captured impure LCNF and ends at the adapted
module. Source-to-capture adequacy, emitted binary correctness and finite
engine stack limits remain separate questions.

# When the host supplies the answer

Suppose `main x` calls `tick x` and returns its reply. On input `90`, one
provider can answer `91` and another `92`. Neither answer occurs in the
input. Scalar routing excludes this call because its return guarantee
requires an input position for the result. We can locate the request
before asking what the provider does.

:::definition "scalar-request-boundary" (owner := "scalar") (parent := "contracts") (uses := "external_request_protocol, structured-target-step, concrete-runtime-relation") (lean := "Fir.FirstRequest.WordExternal, Fir.FirstRequest.Resolved, Fir.FirstRequest.Reaches, Fir.FirstRequest.Exported") (autoDeps := false)
A word external has a single `UInt64` argument and a single `UInt64`
result. At the request the source has saved the result variable, the
remaining code, the environment and the join points. Wasm has loaded the
same bits and is about to execute the imported `call`. Next come a
`local.set` to the result slot and the compiled remainder of the caller.
The import index selects an installed host function with the declaration's
metadata. The stores still agree on the world and prior events.
:::

:::theorem "scalar-first-request" (owner := "scalar") (parent := "execution") (uses := "scalar-request-boundary, named-entry-prepare") (lean := "Fir.FirstRequest.ofRows, Fir.FirstRequest.checked") (autoDeps := false)
Take a successful `checkUnifiedCompilation` with safe closure flow. Select
a code declaration with a single word parameter and an effective result
kind. Its first binding calls a word external on that parameter. The
compiler fixes the export before the input or provider is chosen. For
every word and every concrete provider, both machines reach the
{bpref "scalar-request-boundary"}[request boundary]. No reply is needed.
:::

:::proof "scalar-first-request" (uses := "named-entry-prepare, external-site-static, paid-external-direction")
Start with the {bpref "named-entry-prepare"}[fresh entry frame]. At a
validated binding, reconstruct the argument and result kinds from the
declaration. Invert the adapted binding and resolve the call index in
the actual module. The single word forces one `local.get`. Its value
follows from the local relation. Push the source bind frame and carry
both older stacks unchanged. This local argument also works under saved
callers. The remaining code may issue another request.
:::

:::theorem "scalar-first-return" (owner := "scalar") (parent := "execution") (uses := "scalar-first-request, concrete-runtime-relation, source-fuel-runner") (lean := "Fir.FirstRequest.Returns, Fir.FirstRequest.Exported.returns") (autoDeps := false)
Now require that the remaining code returns the bound variable directly.
Suppose the two implementations answer this request with the same word
and world, preserving both heaps and the source allocation frontier.
Both runners return that word, record exactly one matching event and
preserve the runtime relation with the same witness. Six source steps
and one unit of Talos call depth suffice. Larger budgets give the same
results.
:::

:::proof "scalar-first-return" (uses := "scalar-first-request, external_request_protocol, concrete-runtime-relation")
Decode the payload at the {bpref "scalar-first-request"}[first call].
Apply the two reply equations there. The host installs the new world and
appends the event. The source restores the saved caller. Its return reads
the result binding. On Wasm the result slot is in bounds by the local
layout, and the next `local.get` reads the very slot just written. The
following `ret` ends the call.
:::

# One reply through several callers

Consider `ask x = helper x` and `helper x = tick x`. If the host answers
`tick 90` with `91`, both functions must return `91`. A test in which
the host echoes the input would miss a caller that read its old argument.
A second legal answer, `92`, tests that compilation did not fix the result.

:::definition "scalar-forwarding-chain" (owner := "scalar") (parent := "contracts") (uses := "scalar-request-boundary, finite-transition-path, structured-target-step") (lean := "Fir.FirstRequest.Forwarder, Fir.FirstRequest.Chain, Fir.FirstRequest.Saved, Fir.FirstRequest.SavedTarget, Fir.FirstRequest.AtImport") (autoDeps := false)
Each declaration on the selected path takes one word, calls the next
declaration on that parameter and immediately returns the result binding.
The final call is to a word external. Let `n` count only the internal
calls, so the example has `n = 1`. There is no shape restriction on
unrelated declarations. At the request, the source has saved a binding
for each call. Wasm has saved one frame per internal call and is poised
to call the import with the original argument.
:::

:::theorem "scalar-forwarding-source" (owner := "scalar") (parent := "execution") (uses := "scalar-forwarding-chain, source-fuel-runner") (lean := "Fir.FirstRequest.Chain.issue, Fir.FirstRequest.Chain.source") (autoDeps := false)
Starting above any source caller stack, `2*n + 2` silent steps reach
the point that issues the request. At a fresh entry, if the host replies
with a word and a new world while preserving the heap and allocation
frontier, `4*n + 6` source steps suffice to return that word. The trace
contains only the request and its reply as one event.
:::

:::proof "scalar-forwarding-source" (uses := "scalar-forwarding-chain, external_request_protocol")
Each declaration entry binds the parameter, then its call saves one
continuation. Answer the request once. Each of the `n + 1` continuations
binds the returned word and yields that same value. The final step
observes the result with no caller left.
:::

:::theorem "scalar-forwarding-code" (owner := "scalar") (parent := "execution") (uses := "scalar-forwarding-chain, named-entry-prepare") (lean := "Fir.FirstRequest.ForwardsTo, Fir.FirstRequest.Forwarder.lower, Fir.FirstRequest.ForwardsTo.enter, Fir.FirstRequest.ForwardsTo.resume") (autoDeps := false)
In a checked compilation with safe closure flow, each internal edge
selects the callee's exported function index. Its caller loads the word,
calls that index, then stores and reads the same result slot before
returning. The caller passes on the entire store returned by the callee.
:::

:::proof "scalar-forwarding-code" (uses := "named-entry-prepare, physical-argument-row, structured-target-step")
Use the generated declaration row to identify the numeric call. Invert
the compiled binding and the adapted return. The argument relation fixes
the bits loaded by `local.get`. The local layout puts the result slot in
bounds. One load and one call enter the callee. The Talos rule for a call
resumes with the returned word, which the validated write and read preserve.
:::

:::theorem "scalar-forwarding-return" (owner := "scalar") (parent := "execution") (uses := "scalar-forwarding-chain, concrete-runtime-relation, source-fuel-runner") (lean := "Fir.FirstRequest.Relays, Fir.FirstRequest.Chain.checked") (autoDeps := false)
For every such source chain with safe closure flow and successful checked
compilation, one export works for every input word and provider. The
target reaches the resolved import in `2*n + 1` steps with the original
store. Neither machine needs a successful reply to reach the request.

If the implementations give matching successful replies as in the
{bpref "scalar-first-return"}[direct return], the runners agree on the word,
the single event and the final world. The same runtime witness works at
the end. Source fuel `4*n + 6` and target call depth `n + 1` suffice
independently, including any extra budget.
:::

:::proof "scalar-forwarding-return" (uses := "scalar-first-request, scalar-first-return, scalar-forwarding-source, scalar-forwarding-code")
The last declaration uses the {bpref "scalar-first-request"}[first request]
and {bpref "scalar-first-return"}[direct return]. For an older caller,
prepend the {bpref "scalar-forwarding-code"}[two target steps] and save
its continuation below the existing frames. On return, use the callee's
execution at one less call depth. The {bpref "scalar-forwarding-source"}[source execution]
accounts for the matching bind and return. No caller consults the host again.
:::

The exact bounds rely on each caller forwarding the reply immediately.
A caller that invokes `tick` again needs a simulation that can resume
the computation after the first reply.

# An import inside the simulation

A host may refuse `tick 90`. Both machines must reach the call before
we ask the host for an answer. If it returns `91`, the next source state
holds a value. There is no internal function body to enter.

:::definition "scalar-visible-link" (owner := "scalar") (parent := "contracts") (uses := "scalar-request-boundary, external_request_protocol, concrete-runtime-relation") (lean := "Fir.Scalar.Visible.wordService, Fir.Scalar.Visible.Supported, Fir.Scalar.Visible.Answers, Fir.Scalar.PendingImport, Fir.Scalar.Visible.Linked") (autoDeps := false)
Use the scalar syntax check with `wordService` as the policy for calls to
external declarations. Each such call has one word parameter and one word
result. The check establishes scalar signatures, the body restrictions
on code of known origin and the closure flow condition for compilation.
The execution relation retains the root ABI, the installed provider and
all saved binds. At an import it also records the argument, result slot,
continuation, validation and remaining resources.

For each successful source request reached from this entry and input,
the reply preserves the heap and allocation frontier. At every related
concrete runtime the host must supply the same word and world while
preserving its heap. When the source refuses, the host owes no reply.
:::

:::theorem "scalar-visible-step" (owner := "scalar") (parent := "execution") (uses := "scalar-visible-link, ranked-trace-simulation, structured-target-step") (lean := "Fir.Scalar.stageImport, Fir.Scalar.PendingImport.request, Fir.Scalar.PendingImport.refused, Fir.Scalar.PendingImport.resume, Fir.Scalar.Visible.Linked.offered, Fir.Scalar.Visible.Linked.beforeReply, Fir.Scalar.Visible.Linked.advance, Fir.Scalar.Visible.simulation") (autoDeps := false)
At a validated word call, pushing the bind frame matches one generated
local read. Both sides stop before dispatch with the prior observations
unchanged. This step needs no response. Under the reply condition,
dispatch of a successful request matches one imported call, records
one event and leaves the word ready to bind. The ranked simulation
permits earlier saved callers at both steps. Until the first reply,
the target store equals the entry store.
:::

:::proof "scalar-visible-step" (uses := "scalar-first-request, external-site-static, concrete-runtime-relation")
Use the {bpref "scalar-first-request"}[argument and import calculation]
at the current validated instruction. Validate the continuation before
consulting the provider. A successful response transports the resources
to the destination bind with no allocation. Internal steps and staging
preserve the store. A successful dispatch appends an event, so an empty
trace guarantees the store is still the initial one. The pure primitive
contracts carried in the frames use a rejecting implementation. The actual
host equation comes from the reply condition on the reached request.
:::

:::theorem "scalar-visible-execution" (owner := "scalar") (parent := "execution") (uses := "scalar-visible-link, unified-compilation-equations, return-post, finite-transition-path") (lean := "Fir.Scalar.Visible.start, Fir.Scalar.Visible.Linked.cut, Fir.Scalar.Visible.Linked.forever, Fir.Scalar.Visible.returned") (autoDeps := false)
Given successful compilation and the syntax check above, select an
internal entry of positive arity with a result kind. One export works
for every input with a fresh encoding. Under the reply condition,
each finite execution prefix after entry has a matching Wasm prefix.
An infinite run has a single infinite target path with cofinal matching
positions. The world and event sequence agree at each cut. If the source
returns, the Talos runner eventually returns the related value and final
store at every sufficiently large fuel budget.
:::

:::proof "scalar-visible-execution" (uses := "scalar-visible-step, named-entry-prepare, source-run-prefix")
Construct the initial pair from the generated export. Apply the
{bpref "scalar-visible-step"}[step rule] along the chosen execution.
A decreasing rank rules out infinitely many consecutive empty target
segments. At a final yield, unwind the remaining labels and read the
physical result using the store at that cut.
:::

For visible calls, a source refusal is matched only up to the request.
The host may behave differently afterwards. The
{bpref "scalar-routing-correct"}[scalar routing corollary] also accounts
for rejected inputs and reflects target answers back to the source.
Those conclusions require separate arguments for programs with imports.
