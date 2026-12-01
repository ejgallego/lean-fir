# Agent Mailbox Protocol

> Historical reference. FIR now uses direct handoffs and [live status](../coordination/STATUS.md).
> The existing ignored mailbox is for offline reading. The examples below
> describe the former workflow; do not deliver new events or bind routes.

The agent mailbox is a small local event log for coordinating work without
turning branch or worktree state into a task database. It supports two common
cases:

1. agents working in different linked worktrees of the same project; and
2. agents coordinating changes between dependent projects.

Mailbox contents are local coordination state. They are ignored by Git and do
not replace commits, tracked design documents, issues, or pull requests as the
durable record of a decision.

## When to use the mailbox

Use a thread for a cross-owner dependency, shared-contract decision, overlapping
edit, blocker, or independently consumable integration result. Routine work
inside an assigned lane and milestone does not require a new request or root
permission for each lemma. Consult the relevant thread at task entry, handoff,
or when a dependency changes; do not poll between local steps.

Batch updates around changed decisions or consumable results. Do not send
acknowledgements of acknowledgements, unchanged-blocker reminders, or new
threads just to confirm closure. Existing acknowledgement/closure transitions
below still apply once per actual request. The protocol is a handoff mechanism,
not a per-commit work scheduler.

Be quiet by default. Before notifying anyone, name the recipient and the action
or decision they need now. Assignments, required reviews/decisions, material
blockers and dependency transfers warrant a notification; ordinary evidence,
acknowledgements, landing receipts and requester closures do not. Record required
protocol receipts silently, without a second chat/queue copy. No broadcasts,
routine progress digests, generic completion notifications or completion echoes.
Consult canonical state at the next relevant action boundary, not between local
steps. Answer explicit human status requests with one consolidated readback.

An actionable handoff normally has four lines:

```text
Outcome: ready, blocked, landed, or no-action
Head/PR: exact checkpoint and review surface when applicable
Decision: recipient and the one action needed now, or none
Evidence: one file or report containing checks and detailed rationale
```

Keep inventories, hashes and command logs in that evidence. A completion may need
review, but its kind alone does not justify waking anyone. These presentation and
notification rules do not change acknowledgement, ownership or archival validity.

## Canonical Mailbox

Each project has one canonical mailbox:

```text
<primary-checkout>/.fir-mailbox/
```

The primary checkout is the stable root checkout shown first by
`git worktree list --porcelain`. Agents in linked worktrees must use that
mailbox rather than creating `.fir-mailbox/` below their current worktree. The
repository commands resolve the primary checkout automatically:

```bash
scripts/mailbox check
scripts/mailbox list
```

Compact `list` shows the latest 20 threads after applying its address/state
filters, ordered by parsed activity timestamps with deterministic thread-ID ties.
It reports the omitted count when bounded. `list --verbose`, `list --all` and
`list --json` are uncapped; `--all` also includes terminal history. `--for`,
`--state` and `brief MESSAGE-ID` retain their existing meanings. Full diagnostics
remain available through `check` and verbose inspection. Historical states are
not a roster of running agents.

Use `--mailbox PATH` only for an explicit alternate or test mailbox.

## Thread Home And Addressing

A thread lives in the canonical mailbox of the project that owns the requested
code change.

- A FIR agent requesting work from another FIR agent uses the FIR mailbox.
- An Illuminate agent requesting a FIR generator change uses the FIR mailbox.
- A FIR agent requesting Illuminate validation uses the Illuminate mailbox.

All request, acknowledgement, update, completion, and closure messages remain
in the same thread home. Participants use `project/agent` addresses such as:

```text
fir/root
fir/wasm-gen
lean-zip/root
illuminate/hit-scene
```

Use `project/*` when any agent in the destination project may claim the work;
a concrete `project/agent` recipient may be claimed only by that agent. For
work spanning more than one owning project, open one thread per project and
link them with `parent-thread` or `depends-on`; do not grant ambiguous write
ownership across repositories in one thread.

## Message Files

Protocol v1 stores one immutable Markdown file per message in the mailbox
directory (or `archive/` after terminal-thread archival):

```text
.fir-mailbox/ROOT-FIR-20260813-001.md
.fir-mailbox/FIR-ROOT-20260813-001.md
```

The filename must equal `<message-id>.md`. IDs have the form:

```text
<FROM>-<TO>-<YYYYMMDD>-<NNN>
```

`FROM` and `TO` are short uppercase project or agent codes. The date is the
local date from the message timestamp, and `NNN` is a sender-controlled daily
sequence. A reply receives a new message ID and retains the original request's
`thread-id`.

Never edit a delivered message. Corrections and changed decisions are new
`update`, `handoff`, `completion`, or `cancellation` messages. Each new message
must reply to the current tail of its thread, producing a linear event chain.
This makes ownership and the latest state unambiguous.

Compose a complete draft under the current worktree's ignored `.deps/` state,
then deliver it through the repository command:

```bash
scripts/mailbox deliver .deps/mailbox-drafts/ROOT-FIR-20260813-001.md
```

Do not write directly into the canonical mailbox. Delivery validates the
existing event graph and the candidate together, derives the destination
filename from `message-id`, stages a complete mode-600 file under the
mailbox's reserved `tmp/` directory, and publishes without overwriting an
existing identity. A delivery lock serializes concurrent writers. The source
draft is retained. A malformed draft or invalid transition never becomes a
mailbox event.

Before receiving messages, bind each stable mailbox address to the current
Codex session. Prefer the exact UUID printed by `codex queue`; an exact name is
accepted only when the local Codex session index resolves it uniquely:

```bash
scripts/mailbox route bind fir/root \
  019f6b4e-540b-77e3-b7e7-a47feb55e777
scripts/mailbox route list
```

Routes live in the ignored canonical mailbox, not in tracked coordination
state. A route records both the exact UUID and its indexed name. This makes role
changes such as `fir/root` moving to a Codex session named `wasm-gen` explicit
without making that ephemeral name part of the portable protocol.

By default, successful `deliver` publishes the event and prints one local
delivery receipt, without route lookup or queueing. `--notify` explicitly resolves
the stable recipient and runs `codex queue` against its UUID;
`--notify-session <UUID or exact name>` explicitly opts in with a direct session,
bypassing route lookup. Use either only when that recipient needs to act now.
A missing, malformed, duplicate, or renamed route produces a visible warning
after explicitly notified delivery; so does a queue failure. Neither problem
removes, rewrites, or invalidates the immutable event. A delivery receipt is not
a reason for a second acknowledgement or completion broadcast.

### Restricted-shell notification workflow

In a restricted Codex shell, the `codex queue` child spawned by
`scripts/mailbox deliver` may not inherit the access granted to a direct
`codex queue` invocation. The observed symptom is a notification failure even
though the state database is writable and a direct invocation succeeds. The
mailbox event has already been published in that case: do not redeliver it.
When a recipient needs to act, use this split flow in that environment, avoiding
the nested write and duplicate-warning cycle. Routine receipts stop after delivery:

```bash
# Substitute the draft, message ID, and session UUID for the placeholders.
scripts/mailbox deliver .deps/mailbox-drafts/<MESSAGE-ID>.md
scripts/mailbox route list
codex queue --thread <SESSION-UUID> --message 'Outcome: ready. Head/PR: <HEAD>. Decision: <RECIPIENT> review. Evidence: <MESSAGE-ID>.md in the canonical mailbox.'
```

Run `codex queue` as its own direct command, not as a child of the delivery
script. If the direct command also fails, leave the mailbox event intact and
request the needed Codex-state access; do not bypass approvals or write the
state database by hand.

`--no-notify` remains a compatibility spelling of silent delivery. It cannot be
combined with `--notify` or `--notify-session`; those two opt-ins are also mutually
exclusive. Notification attempts are bounded to five seconds.
The event file, not the best-effort Codex notification, is authoritative.

## Header

Every message starts with a deliberately restricted front matter header. Each
field is one line; protocol v1 does not use nested YAML values.

```markdown
---
protocol: agent-mailbox/v1
message-id: ROOT-FIR-20260813-001
thread-id: ROOT-FIR-20260813-001
in-reply-to:
time: 2026-08-13T14:30:00+02:00
from: lean-zip/root
to: fir/*
kind: request
state: open
requires-ack: true
subject: persist interpreted constants across calls
---

## Request

Describe the problem and evidence.

## Acceptance

- State the observable completion conditions.

## Constraints

- State retained ownership, prohibited approaches, and publication limits.
```

Required fields for every message are:

- `protocol`: exactly `agent-mailbox/v1`;
- `message-id`: the immutable message identity;
- `thread-id`: the opening request's message ID;
- `in-reply-to`: empty for the request, otherwise the current thread tail;
- `time`: ISO 8601 with `Z` or an explicit UTC offset;
- `from` and `to`: `project/agent` addresses;
- `kind` and `state`: one of the combinations below; and
- `subject`: a concise behavior-oriented summary.

A request also requires `requires-ack: true` or `false`. Normal implementation
and investigation requests use `true`. `false` is reserved for a no-claim
request that the requested project may complete directly; it does not open an
unowned stream of work updates. An acknowledgement and a handoff require an
`owner` address. `from` and `owner` must name concrete agents; only `to` may use
the `project/*` wildcard. Completion, closure, and cancellation messages
require `disposition`, ensuring that terminal coordination state names its
durable outcome.

The following operational fields are optional:

- `owner`: current `project/agent` owner;
- `worktree`: project-relative `.worktrees/<slug>` or `none`;
- `branch`: the implementation branch;
- `base` and `head`: abbreviated or full 7--64 character hexadecimal Git
  object IDs. An integration checkpoint requires a complete 40- or 64-character
  `head`; abbreviated heads remain ordinary progress metadata;
- `worktree-state`: `clean` or `dirty` (omit it when `worktree` is `none`);
- `publication`: `local-only`, `pushed`, `draft-pr`, or `published`;
- `disposition`: one of the durable outcomes defined below;
- `parent-thread`: a parent coordination thread; and
- `depends-on`: a comma-separated list of prerequisite thread IDs.

`owner` appears only on acknowledgement and handoff messages; `disposition`
appears only on completion, closure, and cancellation messages; and
`parent-thread` and `depends-on` appear only on opening requests. Linked thread
IDs are syntax-checked locally, but may name threads in another project's
mailbox and therefore are not required to exist in the current mailbox.
Optional fields must be omitted rather than left empty. Dependency lists cannot
contain the current thread or repeat an ID.

Publication states describe observable exposure: `local-only` has no remote
branch, `pushed` has a remote branch but no PR, `draft-pr` has a draft PR, and
`published` has a non-draft PR or an equivalent public review surface.

Disposition values describe a completion or termination outcome:

| Disposition | Meaning |
| --- | --- |
| `ready-for-review` | Work or evidence is complete and awaits requester review. |
| `implemented` | The requested behavior has a durable implementation. |
| `decided` | An investigation or interface decision has a durable conclusion. |
| `rejected` | The request was considered and intentionally declined. |
| `no-action` | Investigation found that no change is needed. |
| `landed` | The result was merged or otherwise adopted. |
| `superseded` | Another recorded thread or result replaced this one. |
| `archived` | Useful evidence was retained outside the active mailbox. |
| `discarded` | No result or evidence needs to be retained. |

## Kinds And States

Protocol v1 uses a small state machine:

```text
open --acknowledgement--> claimed
claimed --update/handoff--> claimed | in-progress | blocked
in-progress | blocked --update/handoff--> in-progress | blocked
claimed | in-progress | blocked --completion--> completed --closure--> closed
open --direct completion when requires-ack is false--> completed
open | claimed | in-progress | blocked --cancellation--> cancelled
```

The message kinds are:

| Kind | State | Meaning |
| --- | --- | --- |
| `request` | `open` | Open a new thread. |
| `acknowledgement` | `claimed` | Claim ownership and name the lane. |
| `update` | `claimed`, `in-progress`, or `blocked` | Add evidence, a decision, or a blocker. |
| `handoff` | `claimed`, `in-progress`, or `blocked` | Transfer ownership or a dependency. |
| `completion` | `completed` | Finish implementation or investigation. |
| `closure` | `closed` | The requester accepts the completion. |
| `cancellation` | `cancelled` | Terminate without completion. |

Do not invent ad hoc kinds for ordinary correspondence. Record a decision as
an `update` when the thread remains active, or as a `completion` when the
request asked only for an investigation or decision. The requester accepts a
completed decision with `closure`.

If `requires-ack` is `true`, no work-state transition may precede an
acknowledgement. The acknowledgement sender and owner must be the same agent in
the requested project. Updates may come from the current owner or the
requesting project; handoff and completion come from the current owner. A
handoff keeps ownership in the requested project. Cancellation comes from the
requesting project or current owner, and closure comes from the project that
opened the request. Replies address the other participating project, or the
shared project for same-project threads. Closed and cancelled threads are
terminal.

## Worktree Ownership

Before opening or claiming an implementation lane, read the mailbox and run:

```bash
git worktree list
```

The primary checkout remains the stable coordination base. New implementation
work normally uses:

```bash
git worktree add -b <type>/<slug> .worktrees/<slug> <base-commit>
```

An implementation acknowledgement should record the project-relative
worktree, branch, base commit, intended write scope, and publication boundary.
Write scope stays
in the Markdown body so paths can be listed clearly:

```markdown
---
protocol: agent-mailbox/v1
message-id: FIR-ROOT-20260813-001
thread-id: ROOT-FIR-20260813-001
in-reply-to: ROOT-FIR-20260813-001
time: 2026-08-13T15:10:00+02:00
from: fir/wasm-gen
to: lean-zip/root
kind: acknowledgement
state: claimed
owner: fir/wasm-gen
worktree: .worktrees/wasm-generation
branch: wasm/generation
base: 515bf40
publication: local-only
subject: persistent package interpreter accepted
---

## Write Scope

- `Fir/Wasm/Emit/`
- `integration/talos/artifact/`

No push or public PR is authorized.
```

The claim prevents another agent from opening an overlapping lane. A later
handoff should name the new owner and the checkpoint it may consume.

## Completion Checkpoints

A completion reports the observable result and enough exact identity for a
dependent agent to consume it:

```markdown
---
protocol: agent-mailbox/v1
message-id: FIR-ROOT-20260813-002
thread-id: ROOT-FIR-20260813-001
in-reply-to: FIR-ROOT-20260813-001
time: 2026-08-13T18:20:00+02:00
from: fir/wasm-gen
to: lean-zip/root
kind: completion
state: completed
worktree: .worktrees/wasm-generation
branch: wasm/generation
base: 515bf40
head: abc1234
worktree-state: clean
publication: local-only
disposition: ready-for-review
subject: persistent package interpreter validated
---

## Outcome

Summarize behavior and compatibility.

## Validation

Record only the review-relevant checks and artifact identities.

## Remaining Work

State explicit follow-up or `None`.
```

## Concise Operational Reports

Mailbox events are an index into immutable checkpoints and evidence, not a
command transcript. Keep the operational body short by default:

- **Outcome:** at most three short bullets describing the behavior, exact
  checkpoint, and compatibility boundary.
- **Validation:** one line per command family or consumer result, with its
  pass/fail status. Name a report path and digest when detailed logs, an import
  inventory, or a large JSON result matters to review.
- **Remaining work:** one explicit next action or `None`.

Do not paste build logs, repeated inventories, source excerpts, raw JSON, or
the same checkpoint facts already present in front matter. A reviewer opens the
named evidence only when the decision needs it. Exceptions and blocked states
still state the precise failing declaration, signature, or invariant inline;
the reproducer and full diagnostic belong in the linked evidence file.

Completion does not authorize pushing, opening a PR, deleting a worktree, or
deleting a branch. Those remain explicit maintainer actions. Public PR bodies
must not include local mailbox paths, worktree names, command transcripts, or
routine coordination notes.

## Immutable Integration Checkpoints

A clean `update`, `handoff`, or `completion` may pin the exact Git object that
an integration owner should consume. The same immutable event must contain all
of these fields:

- a complete 40- or 64-character `head`;
- a concrete project-relative `worktree`;
- `worktree-state: clean`;
- `branch` and `base`; and
- optionally, `publication`.

The validator exposes that event atomically as the thread's
`integrationCheckpoint`. It never constructs a checkpoint by inheriting a
head from one event and cleanliness, branch, or worktree from another. The
human-readable list prints the checkpoint's message ID and exact head; the JSON
view exposes the same object. Abbreviated heads and partial metadata remain
useful progress reports but are not integration targets.

The integration owner consumes the event's exact head, not the current tip of
its named branch. Before landing, verify that the object resolves to a commit
and is a descendant of current `main`, then fast-forward that object:

```sh
git cat-file -e <complete-head>^{commit}
git merge-base --is-ancestor main <complete-head>
git merge --ff-only <complete-head>
```

No tag is required: the immutable message and complete object ID already pin
the checkpoint. Unless explicitly paused, the producer may continue in-scope
work on the same lane branch or a successor while preserving that object.
A separate successor branch is useful for isolation, not mandatory. Open a new
thread only when the successor is independently consumable or needs a new
cross-owner decision; name the preceding thread in `depends-on` if still open.
Do not silently replace a pinned checkpoint with later branch-tip work.

If another landing makes the pinned object non-fast-forwardable, integration
stops. The producer rebases the checkpoint and then its successor in order and
sends a new immutable checkpoint event. Landing or rejection completes the
integration thread with an explicit disposition. Worktree or branch cleanup
still requires separate maintainer authorization.

## Durability And Cleanup

Before closure, the completion or closure message identifies the durable home
of the outcome:

- a commit or landed pull request;
- a retained branch for useful or rejected experimental evidence;
- a tracked design document; or
- an explicit decision that the evidence is disposable.

Delete mailbox files only when the thread is `closed` or `cancelled` and its
durable disposition is recorded. Delete the complete thread, not selected
events. Open, claimed, blocked, completed-but-unclosed, and unacknowledged
threads remain.

Prefer non-destructive archival to deletion:

```bash
scripts/mailbox archive          # read-only plan and pending-review count
scripts/mailbox archive --apply  # maintainer-authorized maintenance only
```

This moves whole terminal threads into `.fir-mailbox/archive/`, preserving
every event byte. Nonterminal threads (including `completed`) and terminal
threads transitively referenced by them remain in place. References include
message IDs in prose, not only `parent-thread` and `depends-on`. Age never
closes a thread; reconcile completed work only from its recorded acceptance,
in the original thread and under the requester's authority. Review that queue
with `scripts/mailbox list --state completed --verbose`.

`check`, `brief`, `list --all`, and delivery's ID/transition checks include
archived history. `brief` prints the historical path when applicable. There is
no separate database, index, daemon, or automatic pruning. This reduces active
directory clutter, **not total disk usage or validation work**. Use current
main's mailbox tool from old worktrees: pre-archive tooling sees only the flat
files. A reserved `ARCHIVE.md` guard makes those older readers fail closed
rather than deliver with incomplete ID/transition validation. Upgrade or invoke
the primary checkout's current tool; do not remove the guard.

Archival takes the delivery lock and renames files on the same filesystem.
Interrupted moves remain valid across the two directories: after confirming
no operation is running, remove a stale `tmp/delivery.lock` and rerun `archive
--apply`. A concurrent read may need retrying during movement. Do not manually
split, edit, or delete archived threads. Archive integrity failures block
delivery just like failures in the active directory.

Mailbox deletion does not authorize worktree or branch deletion. Worktree
retirement separately confirms cleanliness, commit reachability, remote/PR
state, and maintainer approval.

## Commands

Read one event without emitting its complete Markdown body:

```bash
scripts/mailbox brief W7-ROOT-20260916-002
```

It prints the message identity/checkpoint plus capped outcome, validation, and
next-boundary lines. Use the event file only when that summary requires a
decision or the named evidence must be inspected.

Validate and atomically publish one complete draft:

```bash
scripts/mailbox deliver .deps/mailbox-drafts/<message-id>.md
```

Manage the canonical mailbox's local Codex routes:

```bash
scripts/mailbox route bind <project/agent> <UUID-or-unique-exact-name>
scripts/mailbox route list [--json]
scripts/mailbox route unbind <project/agent>
```

Explicitly notify a recipient who needs to act, using its route or a direct session:

```bash
scripts/mailbox deliver <draft> --notify
scripts/mailbox deliver <draft> --notify-session <UUID-or-exact-name>
```

Plain delivery (or the compatible `--no-notify` spelling) stays silent.

Validate all v1 messages and thread transitions:

```bash
scripts/mailbox check
```

Run the focused protocol contract tests with `make mailbox-test`.

List actionable work (`open`, `claimed`, `in-progress`, or `blocked`):

```bash
scripts/mailbox list
```

The default human-readable list is one line per thread. Select work for one
lane with `--for <address>`. Add `--verbose` for latest operational lane
metadata and, when present, the atomically selected immutable integration
checkpoint. JSON output contains the protocol marker, resolved mailbox path,
active filter, ignored filenames, and the same thread summaries including
`integrationCheckpoint`. A summary is an index into the immutable event files,
not a replacement for their message bodies. Repeat `--state` to select more
than one explicit state.

Select completed work awaiting closure, include all history, or emit JSON:

```bash
scripts/mailbox list --state completed
scripts/mailbox list --all
scripts/mailbox list --json
```

These commands work from the primary checkout or any linked worktree. For an
explicit mailbox:

```bash
scripts/mailbox check --mailbox /path/to/.fir-mailbox
```

Every Markdown file other than `README.md` is treated as a v1 message, so an
obsolete directional ledger fails validation instead of silently remaining in
the mailbox. Non-Markdown files, `README.md`, and non-reserved subdirectories
are ignored and reported so stale mailbox contents remain visible. The
reserved `tmp/` directory is ignored silently; a leftover `delivery.lock`
means an interrupted delivery must be inspected before removing the lock.

## FIR Durable Coordination Boundary

FIR deliberately has two coordination layers:

- `.fir-mailbox/` is ignored local operational state. New requests,
  acknowledgements, decisions, blockers, handoffs, completions, and closures
  use the immutable protocol in this document.
- `coordination/lanes/*.md` and `coordination/BOARD.md` are tracked portable
  milestone snapshots, updated at meaningful milestone or scope changes.
  Lane owners edit their own snapshot; root synthesizes the board.

A v1 completion carries the standard FIR handoff fields but does not authorize
integration. A clean exact integration checkpoint suffices to identify the
candidate; no duplicate status-only commit is required. Keep lasting results
in the code, tests, and relevant design document, and refresh the lane snapshot
at milestone boundaries. Historical snapshot hashes are not live task state.

Directional files such as `root-to-wasm-gen.md` created before this protocol
are legacy ledgers. Preserve active evidence under an ignored `legacy/`
subdirectory, but do not append new requests to them. Linked worktrees must
stop creating independent mailboxes: every new v1 thread uses the primary FIR
checkout's canonical `.fir-mailbox/`.

The former `.agents/mailbox/` location is a read-only migration source. Copy
its complete contents once into `.fir-mailbox/`, validate the new location,
and leave the old tree untouched until the cutover has been observed by every
lane. No new event is delivered to the reserved `.agents/` path.
