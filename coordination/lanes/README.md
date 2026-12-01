# FIR lane snapshots

These are tracked milestone snapshots, not a live roster. Update a snapshot at
meaningful milestone or scope changes, preferably with the functional change.
Use direct handoffs for actionable work, and see [live status](../STATUS.md)
for current ownership. An exact clean checkpoint does not require a duplicate
status-only commit.

## Single-writer ownership

| File | Owner | Branch |
|---|---|---|
| `wasm-gen.md` | wasm-gen | `wasm/generation` |
| `lean-zip-perf.md` | lean-zip-perf | `perf/lean-zip-loop` |
| `wasm-proof.md` | wasm-proof | `wasm/talos-runtime` |
| `lcnf-proof.md` | lcnf-proof | `proof/simpcase` |
| `test-fixtures.md` | test-fixtures | `validation/closure-ownership-fixtures` |

The integration owner may create the initial records for a milestone. After
that bootstrap, each owner edits only its own file. Snapshot updates are
ordinary commits on the lane branch; root alone edits `coordination/STATUS.md`.

`lean-zip-perf` is the narrowly scoped successor to the W7-2 optimization
role. It runs one lean-zip experiment at a time and records a tracked handoff
only for a measured winner. `wasm-gen` retains stable generator ownership and
grants any required W7 implementation-file lease explicitly.

## Record schema

```text
lane:
owner:
branch:
worktree:
state: active | waiting | ready | blocked | released | parked
base:
functional-head:
contract-base:
clean-at-update: true | false
slice:
files:
contracts: none | <contract IDs and effects>
checks: not-run | <exact commands and results>
bug-cards: none | <IDs>
blockers: none | <dependencies>
handoff: none | <what integration may land>
next:
```

`functional-head` is the last code, proof, fixture, or artifact commit. A
direct handoff may pin a later clean commit containing the snapshot. Integration
consumes that exact object even if the producer has advanced its branch.

Use `waiting` when another lane must act first. Use `blocked` only for an
actual impasse, not an ordinary dependency. Use `ready` only after all checks
required by `AGENTS.md` pass and the worktree is clean.

## Integration consumption

The integration owner reads the snapshot at the exact handoff commit:

```sh
git show <checkpoint>:coordination/lanes/wasm-proof.md
```

The owner validates the checkpoint, checks fast-forward ancestry against
current `main`, and lands only the green dependency-ordered slice.
