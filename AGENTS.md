# FIR parallel-development rules

These rules apply to every agent and worktree in this repository.

## Autonomy and coordination

- Work autonomously within the agreed milestone and lane: implementation, proof
  iteration, tests, local commits, and selection of the next lemma do not need
  root permission. Explicit user stops and narrower file leases still apply.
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

## Compiler proof swarms

- Before assigning proof work, name the general theorem, the precise premise
  to discharge or induction case to prove, the quantified domain, the consumer
  and the check that will demonstrate use. For general return, use the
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
claiming a lane. The current lane roster is in `coordination/STATUS.md`.

Toolchain migrations and main pins are root-owned. Compatibility experiments
use the official tooling lane or a track-owned child, not ad-hoc source views
or local pin overrides. After migration, ordinary feature work uses accepted
main's toolchain; no detour through an obsolete compatibility branch is needed.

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

| Owner | Write scope |
| --- | --- |
| Pass-proof lane | `Fir/LeanIR/Passes/`, proof examples and bug cards |
| W6 | `Fir/Wasm/Concrete/`, `Fir/Wasm/Concrete.lean`, proof-side lowering/handles, `integration/talos/FirTalos/`, W6 plans/coverage and bug cards |
| W7 | `Fir/Wasm/Emit/`, `Fir/Wasm/PrettyFormat.lean`, `integration/talos/artifact/`, W7 bug cards |
| Lean-zip performance | `integration/lean-zip/` benchmarks, package ratchets and performance evidence; not manifests or general generation |
| Root | Shared semantics/ABI/instruction surface, `Fir/LeanIR/{Phase,Runtime,Interpreter,PassCorrectness}.lean`, shared examples, root umbrellas/build files, main pins/migrations, manifests outside `integration/talos`, cross-lane coordination |

Track owners may update their own documentation. Coordinate changes to
`README.md`, `docs/pass-correctness-plan.md`, `AGENTS.md`, or another owner's
files through root. Only root edits `coordination/STATUS.md`; each lane alone
edits its `coordination/lanes/*.md` snapshot after initial root seeding.
See `coordination/lanes/README.md` for the schema.

`fir/root` is the standing integration owner (maintainer assignment,
2026-09-09, until reassigned). It serializes integration and resolves shared
dependencies; lane owners choose local implementation steps. W6/W7 do not
inherit root ownership when it is idle. A milestone ends its file lease, not
the standing role. Root may also own a feature lane, but cannot implicitly edit
another lane's files. The live status records cross-lane ownership and decisions.

## Shared semantic contracts

Shared contracts include impure values/runtime, observations and
`ObservationRel`, interpreter execution, common examples, semantic Wasm ABI,
symbolic instructions/modules, W6 layout/runtime consumed by W7, and resident
helper signatures consumed by W6.

Isolate a shared change in its own commit, describe affected consumers, and
bring it directly to root for review and landing. Affected lanes rebase
before dependent work. Never duplicate or weaken a definition to evade this.

W6/W7 proceed concurrently: W7's `generation-ready` means standalone/linked
engine checks passed with signature, contract base and artifact digest; W6's
`contract-proved` means implementation-to-host refinement and its proof cone
passed; integration's `linked/accepted` means linked/import-closure checks
landed. These claims are distinct. Signature/contract changes return to the queue.

Lean-zip performance runs one measured experiment from an immutable accepted
package. It needs a narrow W7 lease before editing W7 implementation. Use
focused differentials and balanced benchmarks; discard losers or hand repeatable
winners to W7 for complete gates. Experiments do not open W6 proof requests;
only generation-accepted winners do. Root integrates.

## Direct handoffs and checkpoints

- Use a direct session message (for example `codex queue` or `agy`) for an
  assignment, decision, material blocker, or dependency another owner needs now.
  Keep session IDs local. Record routine evidence without sending a message.
- Give the owner, worktree, branch, base, write scope, and publication boundary
  when assigning work. Route cross-project work to the project owning the code.
- Review and land the exact clean commit named in the handoff. Preserve that
  object while the lane continues on the same branch or a successor. A newer
  branch tip is a separate review subject.
- Put enduring decisions in the relevant tracked docs. Update lane snapshots
  only for meaningful scope or milestone changes. Root maintains the live status
  when ownership, dependencies, reviewed checkpoints, or decisions change.
- Keep `.fir-mailbox/` as ignored local history for offline reference only. Do
  not create new events or require protocol receipts before work or integration.
- Root owns green main landings. Remote publication and destructive cleanup
  require separate maintainer authorization.

## Integration and validation

Commit coherent local steps; group them into a useful tested integration
result. Do not wait for a whole research milestone, or hand off every helper.
Rebase after relevant shared-contract changes and when needed for fast-forward
integration; batch unrelated main advances at the next integration boundary.
Never merge main into a feature branch or rewrite another agent's branch.
If main advances during review, preserve the reviewed object and arrange one
refreshed checkpoint. Root alone lands with `git merge --ff-only`.

Use Lean Beam for Lean iteration and focused checks for local steps.
At an integration candidate, run:

- `git diff --check` and `make check`;
- for Wasm/Talos code or proofs, `make talos-check` after worktree-local
  `make talos-setup`, plus the focused `lake build` proof cone;
- for W7 artifacts, `bash integration/talos/artifact/check.sh`
  (browser checks through `FIR_BROWSER`).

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
A tracked `ready` snapshot with `clean-at-update: false` is invalid.
