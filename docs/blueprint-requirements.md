# What FIR needs from Verso Blueprint

29 December 2026. Notes for review, and input for the Blueprint evaluation chapter.

Principle, set by the maintainer: when Verso Blueprint does not do what FIR
needs, ask for the feature. Do not build a tracker or adapt the text around it.

Method: FIR's `blueprint/` at `95831dc10`, pinned to Verso Blueprint `0721e601b`,
read against the Verso Blueprint sources and docs at `23f629e26`. "Exists" below
means found in those docs or sources. Nothing was prototyped.

## What FIR will do itself

1. Reduce the site to one page: the final theorem, its open conditions and the
   counterexamples. Other chapters go, or become docs.
2. Remove hand-written status: scorecards, component tables, commit references.
3. Tie open conditions to the fields of `FirTalos.Linking.Joint.Gaps`.
4. Drop the entries of superseded theorems when their files go.

Items 2, 3 and 4 need the requirements below to work well.

State on 1 January 2027. Items 2 and 3 are done for the scorecard: the overview
shows the premises of `goal_of_gaps_covered` and the coverage of each helper, computed by
`blueprint/FirBlueprint/Status/`. The premise reader there is a stopgap. Delete
it when Verso Blueprint has `open_premises`, its approved design for R4, where
each premise becomes a node. Helper coverage is specific to FIR and stays.
Live counts by tag (part of R3) are upstream in #773 and #774. R1 and R2 wait
for a measurement on FIR.

## Evidence

| Observation | Where |
| --- | --- |
| `open-part3-bridge-to-correct` asks to state and prove the bridge to `Correct` and to align the primitive table. `correct_of_gaps` on `main` does both. Only its memory condition, `Gaps.certificate`, is still open. The entry shows none of this. | `UnifiedFrontier.lean:1304` |
| `open-part3-public-io-and-privacy` asks to replace a declaration-wide privacy premise. `private_of_publicImported` derives it now. The entry did not notice. | `UnifiedFrontier.lean:1319` |
| The overview prints the final goal as text, with `scalarPrimitives`. The proof uses `callPrimitives`. Both names exist, so a name check cannot see this. | `Overview.lean:92-104` |
| Entries cite `Contract.lean:673` and `Contract.lean:707` by line number. Nothing checks such a citation. | `UnifiedFrontier.lean:1249`, `1306` |
| The introduction, overview, counterexample and evaluation chapters report status "at" commits `68976fe37` and `ddbbbb2d9`. | chapter headings |
| 129 MB of site for 169 nodes. The manifest is 37 MB and the largest page 14.7 MB. | Evaluation chapter |

So the live count is not live: it counts tags that a person adds and removes.

## Requirements

Each one says what would convince us. P0 blocks the one-page Blueprint.

### R1 (P0). Text goes stale when the Lean it describes changes

Exists: a review judgment binds to its selected content and goes stale when
the selected statement or mapping changes. That is the right mechanism, but it
starts only when a project sets up a review with a named reviewer. FIR has
none, and no sign of that shows.

Needed: tracking by default, for each prose statement with attached Lean.

- The baseline is the text and the statement as they stood when the author last
  confirmed them. It is stored in the repository, so a clone and CI agree.
- If the Lean statement changes and the text does not, the page says so at the
  text, shows both statements, and `vbp` lists it.
- One command confirms the text again. Rebuilding never confirms it.
- CI can fail on stale text.
- Proof-only edits change nothing. A change in a definition that the statement
  uses counts, and the report names that definition.

Test: change `CompilerV2Goal` or a definition below it. The entries that
describe it are listed, and no others.

### R2 (P0). The same for text outside nodes

Every stale status passage in FIR is ordinary chapter prose or a table. It
belongs to no node, so no review can bind it.

Needed: a way to say that a paragraph, table or section speaks about given
declarations or nodes, with R1 applied to it. References already in the text
should count without repeating them.

Test: a paragraph with a reference to `tableContract` is reported when a
premise of `tableContract` changes.

### R3 (P0). Facts in text are computed

Needed: inline and block elements filled from the assessed snapshot at build
time, for at least

- the statement of a declaration, and the premises of a theorem as a list,
- counts and lists of nodes by tag, group or status,
- the axioms of a theorem, and the toolchain and commit of the build.

An unknown name or an empty query is an error. Then a scorecard is a query.

Test: the overview renders `CompilerV2Goal` and its arguments from Lean, and
FIR deletes its scorecard tables and the count script.

### R4 (P0). Nodes from the fields of a structure

`Gaps` is a structure with one field per open condition, each with a docstring.
Lean already knows the list that the Blueprint repeats by hand.

Needed: one directive that makes a node from each field, with the docstring as
text and the field type as statement. A field added in Lean appears. A field
removed in Lean closes its node, and the build reports it.

A field is a proposition to prove, so its node is open by default. An entry
must never look proved because the structure compiles. A field can point to
the theorem that discharges it, checked against the field type.

Test: remove `Gaps.certificate`. The page loses that condition without an edit.

### R5 (P1). Open nodes that notice they are done

An open node is prose with a tag, so it stays open after its proof lands.

Needed: an open node states its expected proposition in Lean. When a
declaration with that type exists and is complete, `vbp` proposes to close it.
`expectNative` and expected propositions look like the base. What is missing
is the authoring path for this and the report.

Test: the bridge entry above, written this way, is reported as proved up to the
premises that remain, and as closed once they are gone.

### R6 (P1). Superseded entries

Needed: `supersededBy` between nodes. A superseded node leaves counts, queues
and the default graph, and its page links to the successor. Deleting its Lean
declaration is then not an error for the project. The relation is a claim by
the author, and the page says so.

### R7 (P1). What changed in a theorem

Needed: a comparison of two builds that lists premises added, removed or
changed for given declarations. For a compiler proof the main risk is a
weaker statement, and today that takes a manual reading of the diff.

### R8 (P1). Safe defaults

- `externalCode.strictResolve` still defaults to `false` at `23f629e26`. A missing
  declaration should be an error unless a project says otherwise.
- Our earlier report on silent requirement cycles: 49 nodes went to waiting
  with exit code 0. Name the cycle and the declarations. Not rechecked.
- A code span in prose that has the form of a source line, such as
  `Contract.lean:707`, or of a declaration that does not exist, deserves a warning.

### R9 (P1). A small site for a small blueprint

Needed: a mode that keeps one page and only the declarations it reaches. The
size should follow the page, not the environment. Aim for a few megabytes for
FIR's page.

## Evaluation

Once the one-page Blueprint exists, measure again:

1. Seed ten changes: five that change a described statement and five
   proof-only. Count what is reported, missed and wrongly reported.
2. Count the hand-edited status lines. The goal is zero.
3. Count the commits that touch `blueprint/` per week. Since 20 December it was
   89 of 1,226 commits.
4. Record build time and site size.
