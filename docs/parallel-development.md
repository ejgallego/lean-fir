# Parallel proof, Wasm proof, and Wasm generation

FIR develops compiler-pass proofs, the W6 concrete-runtime proof, and W7
resident-runtime generation concurrently from one shared final-impure semantic
boundary. The root `AGENTS.md` contains the normative rules; this document
explains the workflow for maintainers.

## Starting a proof swarm

Check `git status --short --branch`, `git worktree list` and the
[live roster](../coordination/STATUS.md). Root integrates on `main`.
Give each writer an isolated worktree, exact base, branch and disjoint
file lease. Keep mutable build state local and follow the cache, scratch
and handoff rules in [AGENTS.md](../AGENTS.md).

The coordinator prepares the [proof brief](../blueprint/README.md#proof-swarms-and-retirement)
once per question against a single reviewed site. Size the swarm to
independent proof obligations. Readers can challenge quantified domains,
check consumer dependencies or construct a counterexample. Give the
general case to one writer. A new example needs a specific question
it can settle. At handoff, show what the general consumer can now derive
and list remaining premises, including any moved into a structure.

## Integration loop

During iteration, use `lean-beam sync FILE` on the edited module and build
the focused proof cone. Keep stderr separate. Report exit status, `ok`,
diagnostic counts and `readiness.save_ready`. Keep structured errors and
omissions on failure. Request all severities only for targeted follow-up.

At a consumable checkpoint, run `git diff --check` against the reviewed base
and `make check`. For Wasm or Talos, also run `make talos-setup` followed by
`make talos-check`. For W7 artifacts, add
`bash integration/talos/artifact/check.sh`. Coordinate full Blueprint builds
and audits at integration. Share results with their exact commit.

Rebase for a changed shared contract or when needed for fast-forward
integration. Batch unrelated advances. Preserve the reviewed object if
`main` moves and agree on a refreshed checkpoint. Root alone lands the
exact reviewed clean commit with `git merge --ff-only <sha>`.

## Track boundaries

The Lean pass proof track covers local transformation kernels such as
`simpCase`, preservation theorems and captured checkpoint conformance.

W6 owns Talos/concrete runtime definitions, representation relations, compiler
simulation, structured-fault proofs, and the theorem relating a stable
resident helper to its concrete host contract. W7 owns the executable resident
helper, checked linking, external-engine execution, import-closure inspection,
and consumer package.

The tracks consume the same impure runtime, interpreter observations, Wasm
ABI, symbolic instruction/module surface, and selected concrete layouts.
Those boundaries are coordinated because an unannounced change can invalidate
another lane. A necessary contract change is landed separately and affected
worktrees rebase before dependent work continues. A Git commit plus an
artifact digest identifies the consumed contract; this workflow does not
require a prematurely frozen numeric ABI version.

## W6/W7 pipeline

W6 and W7 are intentionally concurrent rather than alternate leases on one
worktree:

```text
W7: implement and execute helper N ── handoff ──> W6: prove helper N
W7: implement helper N+1          ─────────────> runs at the same time
```

The synchronization states are `generation-ready`, `contract-proved`, and
`linked/accepted`. A handoff includes the helper signature, source commit,
concrete-contract base, artifact digest, exact checks, and known proof
preconditions. A concrete-layout, runtime-contract, symbolic-surface, or helper
signature change is a contract barrier and goes through `main`.

[`coordination/STATUS.md`](../coordination/STATUS.md) records current ownership
and cross-lane decisions. Only the integration owner edits it. Other owners
send one compact handoff when the integration owner needs to act.

## Integration criteria

A slice is ready when it is narrowly scoped, its worktree is clean, all
required checks pass, semantic assumptions are explicit, and possible
discrepancies have bug cards. A research milestone may span many such slices;
keeping `main` green takes precedence over landing incomplete work early.

Use the handoff format in `AGENTS.md` so the integration owner can determine
whether a fast-forward is safe without reconstructing the agent's context.
