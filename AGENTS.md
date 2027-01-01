# FIR parallel-development rules

These rules apply to every agent and worktree in this repository.

## The commandments

They come before every other rule here, because the project drifted several
times. If your work breaks one, stop and tell Emilio.

1. **The theorem comes first.** Decide what we want to promise. Then pick the
   simplest compiler that can be proved to keep the promise. Never the other
   way round.
2. **The compiler must satisfy the theorem.** Never weaken the statement to
   save a proof, an allocator or an optimisation. Repair the part that fails.
3. **Promise facts about the compiler, never about programs.** That a program
   does not leak or go wrong belongs to a separate theorem about its source.
4. **One theorem for all supported programs.** No final theorems for one
   program or family. They may serve only as tests.
5. **The statement shows only what a user can see:** calls, results, reports,
   how a run ends, and one plain promise about memory. No addresses, counts,
   free lists or block sizes.
6. **No exceptions in the statement.** A counterexample has three answers:
   repair the compiler, repair the source rules, or remove something internal
   from the statement. What FIR does not support yet goes into the one visible
   list of supported programs.
7. **Parts can be replaced.** A new allocator or optimisation never changes the
   functional part of the statement. It changes the memory promise only to
   promise more.
8. **Attack before you prove.** A statement is frozen only when it fits on one
   page, rejects bad compilers, holds on real binaries, and is useful for a
   real program. Try a hard step on a small piece before the full work.
9. **Only Emilio changes a frozen statement,** with the counterexample in view.
   Pass on a decision in Emilio's own words, and mark your reading of it as
   yours. If two agents heard different things, ask before acting.
10. **Say what is true.** Mark each claim as proved, tested, read or guessed.
    When a hard step fails, say so at once and do not adjust the goal.
11. **Long-term quality over shortcuts; avoid rabbit holes.** Invest in clean
    statements, sound architecture, and fast builds even when refactoring is
    real work. Among the paths that keep commandments 1–10, take the shortest.
    Quality decides statements and architecture; speed decides features and
    runtime tuning, which wait until after the proof and are then chosen by
    benchmarks.

## Autonomy and coordination

- Work autonomously within the agreed milestone and lane: implementation, proof
  iteration, tests, local commits, and selection of the next lemma do not need
  coordinator permission. Explicit user stops and narrower file leases still
  apply.
- Coordinate when another owner must act: shared contracts, overlapping edits,
  dependencies/blockers, material scope decisions, or useful integration results.
  Do not turn local proof steps into permission requests.
- Be quiet by default. Before notifying anyone, name the recipient and the
  action or decision they need now. Otherwise update the evidence or live status
  silently. No broadcasts, routine progress digests, receipt echoes, or
  notifications merely because a commit, build, CI run, or closure completed.
- Send one actionable handoff: outcome, exact head/PR, decision needed, and
  one evidence link. Keep inventories, hashes and logs in that evidence.
  Answer explicit human status requests with one consolidated readback.
- Use one thread per independently consumable result, not per lemma. Update it
  when a decision, dependency, ownership, or checkpoint changes. Do not acknowledge
  acknowledgements, repeat unchanged blockers, or open closure-confirmation threads.
- Read `coordination/STATUS.md` and the relevant direct handoff at task entry or
  a dependency decision. Do not poll between proof steps. Unrelated arrivals do
  not preempt the active milestone unless the maintainer or a shared contract
  change requires it.
- Judge proof progress by premises discharged and executable consequences, not
  lemma counts. If blocked, advance an independent obligation of the same theorem
  or report the blocker; do not manufacture wrappers or status chores.

## Single source of truth (HARD RULE)

- **Verso Blueprint (`blueprint/`) is the single source of truth** for theorem
  status, open proof obligations, and the five proof-strategy counts defined in
  [docs/proof-strategy.md](docs/proof-strategy.md).
- Verso Blueprint computes open premises directly from
  `FirTalos.Linking.Joint.goal_of_gaps` and helper coverage from `Check.covers?`
  (`blueprint/FirBlueprint/Status/Current.lean`,
  [docs/blueprint-requirements.md](docs/blueprint-requirements.md)).
  **Every commit that changes `Gaps` or `All.entry` must update its Blueprint
  entry in the same landing** (the Blueprint build fails closed on missing or
  stale mappings). Do not maintain parallel manual scorecards in markdown files.
- `docs/proof-strategy.md` is a concise method guide and `coordination/STATUS.md`
  is a live operational roster only (active owners, branches, worktrees, and
  write scopes). Neither duplicates theorem progress tables.
- **If Verso Blueprint does not track or display what we need, fix Blueprint**
  (in `blueprint/` or upstream `verso-blueprint`); never work around it with
  separate trackers.
- `FirTalos.Linking.Joint.Check.tableContract?` is a diagnostic and regression
  probe, never a shipping replacement for proving `tableContract`'s premises
  universally from `Accepted ∧ Supported`.

## How the commandments are kept (HARD RULE)

They cover `CompilerV2Goal`, `Correct`, `ResultRel`, `LegalInput`, `Accepted`,
`Spec` and every other trusted statement.

- **What stays out of a statement:** emitted bytecode, how helpers are
  recognised, reserve formulas per helper, free lists, and invariants of the
  simulation such as `HeapRel`, `Follows`, `reenter` and `BinaryBlocks`. They
  belong in the proof.
- **One proposal at a time:** a change to a trusted statement or a shared
  contract needs one short RFC, sent through the integration coordinator and
  approved by Emilio, before any work on it lands. Agents do not negotiate
  clauses in parallel threads. Drafts stay on one branch.
- **Diagnose elective widening first:** before proposing or proving an elective
  statement or domain widening (elective = not needed to make a current
  statement true or non-vacuous, and not a proof obligation already owed), list
  the exact first refusal cause and measured marginal gain (programs or
  declarations newly accepted) on `prettyM`, `lean-zip`, `con-leche`, and the
  corpus. A small gain is a stop signal for elective widening, never a veto on
  correctness fixes, non-vacuity, or universal proof obligations.
- **Direction separate from diff:** on material statement or contract
  proposals, the proposer runs a falsification attempt and writes a stop
  condition before asking for review; reviewers then answer separately (a)
  whether the direction is right and (b) whether the exact text/proof holds
  (not forced per lemma).
- **One-page walkthrough & exact-words approval:** every statement RFC includes
  a one-page walkthrough with a concrete example before heavy proof work. Only
  Emilio's exact quoted words linked to revision and scope count as approval
  (general preference is not clause approval, and approval of one revision does
  not carry to the next).
- **Standing class for pure additive primitive rows** *(Emilio's standing
  approval on `f52148cf8`: `"1 done 2 sure"` and `"1 ok"` approving Choice (i)
  with Fable's tightenings)*: purely additive
  `PrimitiveTypes.lean`/`PrimitiveTable.lean` rows for previously unlisted
  names may land via the Primitives Track without a separate Core RFC when they
  use only existing `ArgType` constructors (first `argTypes` row for that name,
  no new `ArgType` constructor or rule), use an existing call route and charge,
  cite a Lean definition body that the row implements (zero `Contract.lean`,
  `Spec/{Model,Step,HeapWF}`, borrow-signature, allocation-route/reserve, or
  layout edits), and land together with their proof, exact Lean citations, two
  independent reviews, 3-way validation (native Lean, `Spec` machine, Wasm
  binary), and the Blueprint sync in the same landing. Opaque `@[extern]`
  functions without a cited Lean body, new `ArgType` constructors or rules, new
  call routes/reserves, modified meanings, borrow-signature changes, and layout
  edits stay in the Core RFC queue.
- **Defects become cards:** file a `bugs/` card and repair the implementation.
- **Milestones first:** do not mix a new statement with proof work that is
  about to land.
- **Gate:** the integration coordinator rejects a handoff that changes a
  trusted statement without this approval. Before each landing they compare the
  trusted definitions, run `#print axioms` (only `propext`,
  `Classical.choice`, `Quot.sound`) and get an independent review.

## Compiler proof swarms

- Before assigning proof work, name the general theorem, the precise premise
  to discharge or induction case to prove, the quantified domain, the consumer
  and the check that will demonstrate use. Use the
  [Blueprint brief](blueprint/README.md#proof-swarms-and-retirement) on the
  coordinator's reviewed site. Share the revision and brief with workers.
- At review, compare assumptions and inspect the consumer's compiled proof.
  If composition is missing, say where. Record counterexamples, non-vacuity
  witnesses and regression checks separately from general proof progress.
- Tag new fixed-program theorem nodes with `program-instance` and a review
  stage (`retire-after-return`, `retire-after-linking`, or `retain-control`; see
  [blueprint/README.md](blueprint/README.md#proof-swarms-and-retirement)).
  Require a same-domain replacement before retiring any specialized proof.

## Correctness by construction

**Establish each invariant at its source. A failure outside the promised
contract does not, by itself, create a requirement or a release gate.**

- Name the consumer, supported operation or theorem, promised invariant and
  component that owns it. Treat extending that contract as a design decision.
- Establish invariants where values are constructed. Carry the evidence
  forward and derive related outputs from the same typed value. For example,
  `CheckedProgram` pairs a program with its `WellFormedAt` proof.
- When evidence does not cross a boundary, check the specific guarantee
  there. For example, an importer may need to reject missing resources
  after a copy. Avoid duplicating the producer's semantics in a validator.
- To justify a blocker, show how a supported operation can violate its
  guarantee or give a counterexample satisfying the claim's hypotheses.
  A theorem covers every input its hypotheses admit, even one the current
  compiler never emits. Keep recording suspected discrepancies early.

For example, swapping two snippet references by hand in generated Blueprint
data probes the audit. It does not show that generation can produce the
mismatch. If an author reorders declarations and a supported rebuild then
shows the wrong code, trace the divergence and fix it where it arises.

## Worktrees and build state

`main` is integration-only. Before editing, run `git status --short --branch`
and confirm the assigned branch and worktree. Check `git worktree list` before
claiming a lane. The current operational roster is in `coordination/STATUS.md`.

Toolchain migrations and main pins are coordinator-owned. Compatibility
experiments use a dedicated tooling branch, not ad-hoc source views or local
pin overrides. After migration, ordinary feature work uses accepted `main`'s
toolchain.

Keep mutable `.lake`, `.beam`, and `.deps` local to each worktree, without
symlinks/shared state. Share only the ignored, mode-700, toolchain-scoped Lake
content-addressed cache. Before direct Lake or Lean Beam commands run:

```sh
export LAKE_CACHE_DIR="$(bash "$(git rev-parse --show-toplevel)/scripts/fir-lake-cache-path.sh")" LAKE_ARTIFACT_CACHE=true LAKE_RESTORE_ARTIFACTS=true
```

The root Makefile exports this automatically. Never substitute the cache for
local `.lake` state. Never use system `/tmp` for FIR inputs, scratch, fixtures,
source views, compiler state or publications; use ignored worktree-local
`.deps` and set `TMPDIR` there when needed.

## Ownership

Use plain descriptive layer names across docs, handoffs, and branches:

| Layer | Write scope |
| --- | --- |
| Semantics & Contract | `Fir/LeanIR/`, `Fir/Compiler/{Arch,Target,Contract,PrimitiveTable,LeafPrimitives,PrimitiveSignatures,HeapWF,...}` |
| Wasm Emitter & Resident Runtime | `Fir/Wasm/Emit/`, `Fir/Wasm/PrettyFormat.lean`, `integration/talos/artifact/` |
| Talos Proofs & Binary Linking | `Fir/Wasm/Concrete/`, `Fir/Wasm/Concrete.lean`, `integration/talos/FirTalos/` |
| Validation & Differential Testing | `Fir/Validation/`, `bugs/`, `integration/lcnf-c-wasm/`, `integration/lean-zip/` benchmarks & evidence |
| Blueprint & Coordination | `blueprint/`, `coordination/STATUS.md`, `AGENTS.md`, `Makefile`, root umbrellas/build files, `main` integration |

Active worktree leases and owners are recorded in `coordination/STATUS.md`.
Coordinate changes to `README.md`, `AGENTS.md`, `docs/proof-strategy.md`, or
another owner's leased files through the standing integration coordinator.
Only the integration coordinator edits `coordination/STATUS.md` and fast-forwards
`main`.

## Shared semantic contracts

Shared contracts include impure values/runtime, `Spec` execution, `HeapWF` and
`CallState`, observations and behavioral refinement, symbolic Wasm
instructions/modules, concrete layout/runtime consumed by the emitter, and
resident helper signatures consumed by Talos proofs.

Isolate a shared contract change in its own commit, describe affected consumers,
and bring it directly to the integration coordinator for review and landing.
Affected lanes rebase before dependent work. Never duplicate or weaken a
definition to evade this.

Emitter and proof tracks proceed concurrently: emitter `generation-ready` means
standalone/linked engine checks passed with signature, contract base, and
artifact digest; proof `contract-proved` means helper-to-host refinement and
its proof cone passed; integration `linked/accepted` means linked/import-closure
checks landed on `main`. Signature or contract changes return to the queue.

Performance experiments run from an immutable accepted package and require an
explicit narrow file lease before editing emitter code. Discard losers or hand
repeatable winners to the emitter/integration owner for full gates; only
generation-accepted winners open proof requests.

## Direct handoffs and checkpoints

- Use `agent-board` mailbox messages (or native `send_message` inside one
  subagent tree) for an assignment, decision, material blocker, or dependency
  another owner needs now. Keep session IDs local. Record routine evidence
  without sending a message.
- Give the owner, worktree, branch, base, write scope, and publication boundary
  when assigning work. Route cross-project work to the project owning the code.
- Review and land the exact clean commit named in the handoff. Preserve that
  object while the lane continues on the same branch or a successor. A newer
  branch tip is a separate review subject.
- Put enduring design decisions in the relevant tracked docs and update
  Verso Blueprint when theorem status changes. The integration coordinator
  maintains `coordination/STATUS.md` when active owners, leases, or reviewed
  checkpoints change.
- Keep `.fir-mailbox/` as ignored local history for offline reference only. Do
  not create new events or require protocol receipts before work or integration.
- The integration coordinator owns green `main` landings. Remote publication
  and destructive cleanup require separate maintainer authorization.

## Integration and validation

Commit coherent local steps; group them into a useful tested integration
result. Do not wait for a whole research milestone, or hand off every helper.
Rebase after relevant shared-contract changes and when needed for fast-forward
integration; batch unrelated `main` advances at the next integration boundary.
Never merge `main` into a feature branch or rewrite another agent's branch.
If `main` advances during review, preserve the reviewed object and arrange one
refreshed checkpoint. Only the integration coordinator lands with
`git merge --ff-only`.

Use Lean Beam for Lean iteration and match validation cost to the stage:

- **Working on a proof:** Lean Beam on the open file only.
- **Local commit:** build the changed files and direct consumers with low
  priority and few threads (`nice -n 19`, `LEAN_NUM_THREADS=4` to `6`,
  `lake -Kjobs=2`).
- **Ready for review:** `git diff --check`, `make check`, plus a build of the
  main theorem if the work affects it. A branch waiting for its base should
  not run full gates; one run on the final stack is enough.
- **Landing on `main` (combined landings):** stack several independently
  audited branches, run the full gate once on the combined stack, and land
  them together (if a check fails, bisect the branches separately):
  - `git diff --check` and `make check`;
  - for Wasm/Talos code or proofs, `make talos-check` after worktree-local
    `make talos-setup`, plus the focused `lake build` proof cone;
  - for Wasm emitter artifacts, `bash integration/talos/artifact/check.sh`
    (browser checks through `FIR_BROWSER`);
  - for Blueprint updates, `make blueprint` and `make blueprint-targets`;
  - trusted-definition comparison, full axiom check, and independent audits
    remain mandatory before every landing.

Documentation-only successors need not rebuild unchanged Talos code: cite its
last checked commit separately, never as fresh exact-head evidence. Full gates
belong at consumable checkpoints, not after every lemma or status message.
A suspected semantic discrepancy gets a `bugs/` card before a workaround.

Make/tooling commands are concise by default; `FIR_VERBOSE=1` gives live output.
Failures retain logs under `.deps/tool-logs/`; one-offs may use
`bash scripts/quiet-run.sh <label> -- <command...>`. GitHub Actions is the durable
validation record; local receipts/build outputs are disposable working state,
not an approval registry. `make check` refreshes scratch and cleans on success;
use `FIR_KEEP_VALIDATION=1` only for a specific investigation. No handoff requires
retaining historical binaries/traces.

## Handoff

A clean handoff reports outcome, exact base/head and contract base, lane,
changed files/contracts, checks/results, bug cards (or none), and follow-ups.
Keep it review-sized: one line per check family; link large evidence by path
and digest. Do not repeat header facts, inventories, JSON or command transcripts.
State the exact failing symbol/invariant inline when blocked.

An exact clean checkpoint is sufficient; no duplicate status-only
commit is required. Keep enduring design/results in the relevant tracked docs.
