import Verso
import VersoManual
import VersoBlueprint
import FirBlueprint.Chapters.W6

open Verso.Genre Verso.Genre.Manual Informal
open Verso.Genre.Manual.InlineLean

#doc (Manual) "VBP evaluation cases and proposed formalization" =>
%%%
tag := "evaluation-findings"
%%%

Can a reader find a useful proof obligation, show why it matters to
a selected theorem and tell which hypotheses remain? Use these cases
when evaluating a Blueprint change against FIR. Record the FIR and VBP
revisions, toolchain, authored change, expected result and observation.
The historical comparison, including the PR475 and heap-miss trials, is
available in this chapter at FIR `06af6f69e`.

Start with `make blueprint` from the FIR root. Run the queries below
from `blueprint/` against that build. Inspect the generated chapter,
declaration and linked source together.

# Evidence for source-semantic claims
%%%
tag := "semantic-experiment-record"
%%%

For a compiler experiment, record the source language subset, program
or generation seed, engines, observations and commands. State the
hypothesis before comparing native Lean, the FIR machine and generated
Wasm. A concrete run can refute a universal claim if the input satisfies
its hypotheses. Agreement covers the inputs and observations exercised.

For the {bpref "card_semantic_debug_experiments"}[proposed source experiments],
keep diagnostic locations separate from observable results. When a
difference involves a reconstructed LCNF rule, check the rule against
the upstream compiler and a captured program before changing a proof.

# BP-FIR-01. Build from the documented starting point
%%%
tag := "bp-fir-01"
%%%

Follow the checkout's build instructions in a fresh worktree. Verify the
toolchain and resolved packages, generate the site, and open a theorem
with both statement and proof. A template advertised for a release
should build with that release's documented command.

# BP-FIR-02. Defining and constructing a premise
%%%
tag := "bp-fir-02"
%%%

Compare {bpref "admission-interface"}[], {bpref "conditional-return"}[]
and {bpref "admission-closure"}[]. The first defines a law. The second
assumes it. The third asks for its construction. Inspect the hypotheses
and FIR's disposition of each claim before recommending work.

# BP-FIR-03. Identify the unfinished role
%%%
tag := "bp-fir-03"
%%%

Run `lake exe vbp query status external-spec`. The
{bpref "external-spec"}[external specification] has a checked signature
and an unfinished implementation. Compare role-specific standing and
the actionable stage with the work queue. A graph cell can combine
the signature and required implementation.

# BP-FIR-04. Check what an edge means
%%%
tag := "bp-fir-04"
%%%

Open {bpref "pure-response-advance"}[the pure external step]. Its proof
uses the pure response law and the paid binding step. Compare the proof
panel with `lake exe vbp query uses pure-response-advance` and check
the reverse relation with `lake exe vbp query used-by paid-external-advance`.
A reference to the invocation budget has a different meaning from
assuming {bpref "address-space"}[uniform safety] at every related frame.

For automatic dependencies, author a consumer before a later association
to a declaration used in its proof. Reorder the two and rebuild. Both
orders should expose the same dependency, its role and its origin.
An explicit citation must survive either order. Check each role
separately when the same label appears on both sides.

# BP-FIR-05. Keep evidence for separate claims
%%%
tag := "bp-fir-05"
%%%

Inspect a theorem's status, its {ref "proof-trust"}[compiled proof]
and the matching execution test. Record which result establishes
formalization, which assumptions the proof uses and which programs
actually ran. A complete proof of a conditional claim can have an
impossible premise. The {bpref "nat-uniform-incompatible"}[natural-number
fragment] provides a test for that distinction.

# BP-FIR-06. Follow a selected goal
%%%
tag := "bp-fir-06"
%%%

Run `lake exe vbp query frontier compiler-return-preservation --full`.
Pick an action and follow each step from the consumer to the exact
requested role. A citation to a statement does not by itself select
the proof of that statement. Compare the path with the
{ref "frontier-cases"}[selected-goal brief].

# BP-FIR-07. Discover the intended Lake project
%%%
tag := "bp-fir-07"
%%%

Run `lake exe vbp discover` in `blueprint/`. The selected project
should identify `FirBlueprintMain.lean` and the Blueprint chapters.
Record the working directory for a reproduction, since the compiler
and the manual have separate Lake projects.

# BP-FIR-08. Inspect a single node
%%%
tag := "bp-fir-08"
%%%

Use `lake exe vbp query node-compact named-entry-row`. Check the
associated declaration and source range. Compare the displayed
{bpref "named-entry-row"}[entry theorem] with the
{bpref "named-entry-checked"}[supported export]. Only the latter
requires the program-wide closure-flow check.

# BP-FIR-09. Detect a transitive hole
%%%
tag := "bp-fir-09"
%%%

In a separate test project, associate the consumer and leave the helper
unassociated.

```
lemma helper : True := by sorry
@[blueprint "target" (autoDeps := true)]
theorem target : True := helper
```

Lean reports {name sorryAx}`sorryAx` among the consumer's axioms.
A complete dependency judgment would be incorrect even if no Blueprint
edge names the helper. Replace its proof with `by trivial` and rebuild.
The inherited hole should disappear. Repeat with the helper imported.

# BP-FIR-10. Review statement identity
%%%
tag := "bp-fir-10"
%%%

Change a hypothesis while retaining the label. The old review concerns
the earlier statement. Recheck the input domain, retained premises and
compiled consumer before applying that review to the new statement.

# BP-FIR-11. State the scope of branch coverage
%%%
tag := "bp-fir-11"
%%%

Start at {bpref "admission-closure"}[] and account for all twenty rows
in the {ref "admission-coverage"}[reviewed inventory]. A theorem can
contribute to multiple rows. Check what remains to connect each result
to the maintained invariant. For example, the
{bpref "schema-admission-bridge"}[schema bridge] retains source safety.

# Completion evidence and frontier advice
%%%
tag := "pr475-status-cases"
%%%

Construct a theorem with an unfinished prerequisite in its statement
and a direct hole in its body. Fix one at a time. Each edit should
remove only the corresponding gap. Compare the declaration, its
consumer and the reasons in `vbp query why-not-complete`. A blocked consumer
can already have a complete proof term relative to its dependencies.

## A direct hole and a blocked consumer
%%%
tag := "pr475-origin-evaluation"
%%%

Compare `lake exe vbp query why-not-complete admission-closure` and
`lake exe vbp query why-not-complete validated-return`. Inspect the
Lean bodies to distinguish a local hole from an inherited dependency.
FIR has marked both claims for statement review after counterexamples.
Neither is eligible for automatic proof assignment.

# Proposed upstream formalization roadmap
%%%
tag := "formalization-roadmap"
%%%

Three properties matter to the {ref "frontier-transitions"}[frontier cases].

* A known transitive hole excludes completion of the affected judgment.
* Fixing one role preserves independent evidence about the others.
* A suggested action identifies a target and a path that justifies
  its relevance to the selected consumer.

Test the last property with missing declarations, cycles and competing
realizations. Report the count of satisfied judgments with its denominator.
A dependency count and a count of judgments answer different questions.
Neither measures the proof effort left.

# Finding the consumer of a heap-miss claim
%%%
tag := "heap-miss-evaluation"
%%%

Start with `lake exe vbp query node-compact heap-miss-closure` and
`lake exe vbp query used-by heap-miss-closure`. Its direct consumer is
{bpref "admission-closure"}[admission closure], which is itself
under statement review. Inspect the three proof citations with
`lake exe vbp query uses heap-miss-closure`. They cover entry,
return and publication.

The {bpref "heap-miss-closure"}[rough claim] asks how to carry construction
evidence through an initializer miss, suspension, return, publication
and binding. The {ref "heap-caller-invariant"}[heap and caller invariant]
gives candidate cases. A useful next result must specify which case
survives which transition. A checked construction lemma alone leaves
the composition and statement review open.
