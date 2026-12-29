# Parallel proof, Talos verification, and Wasm emission

FIR develops source semantics and contracts, Talos verification proofs, and
resident Wasm emission concurrently from one shared final-impure semantic
boundary. The root [AGENTS.md](../AGENTS.md) contains the normative rules; this
document explains the workflow for maintainers.

## Starting a proof swarm

Check `git status --short --branch`, `git worktree list`, the
[live operational roster](../coordination/STATUS.md), and the live five-count
frontier in Verso Blueprint (`python3 scripts/proof_swarm.py counts`). The
integration coordinator lands reviewed commits on `main`. Give each writer an
isolated worktree, exact base, branch, and disjoint file lease. Keep mutable
build state local and follow the cache, scratch, and handoff rules in
[AGENTS.md](../AGENTS.md).

Prepare the [Blueprint brief](../blueprint/README.md#proof-swarms-and-retirement)
once per question against a single reviewed site. Size the swarm to independent
proof obligations. Readers can challenge quantified domains, check consumer
dependencies, or construct a counterexample. Give the general case to one
writer. A new example needs a specific question it can settle. At handoff, show
what the general consumer can now derive and list remaining premises, including
any moved into a structure.

## Integration loop

During iteration, use `lean-beam sync FILE` on the edited module and build
the focused proof cone. Keep stderr separate. Report exit status, `ok`,
diagnostic counts, and `readiness.save_ready`.

At a consumable checkpoint, run `git diff --check` against the reviewed base
and `make check`. For Wasm or Talos changes, also run `make talos-setup`
followed by `make talos-check`. For emitter artifacts, add
`bash integration/talos/artifact/check.sh`. Run `make blueprint` and
`make blueprint-targets` when Blueprint chapters or tracked theorem surfaces
change. Share results with their exact commit.

Rebase for a changed shared contract or when needed for fast-forward
integration. Batch unrelated advances. Preserve the reviewed object if `main`
moves and agree on a refreshed checkpoint. Only the integration coordinator
lands the exact reviewed clean commit with `git merge --ff-only <sha>`.

## Layer boundaries

- **Semantics & Contract:** `Fir/LeanIR/` and `Fir/Compiler/` operational
  semantics, typing/ownership checks, `HeapWF`/`CallState`, primitive tables,
  and behavioral refinement contracts.
- **Talos Proofs & Binary Linking:** `Fir/Wasm/Concrete/` and
  `integration/talos/FirTalos/` representation relations, hosted compiler
  simulation, resident helper refinement, and binary linking contracts.
- **Wasm Emitter & Resident Runtime:** `Fir/Wasm/Emit/` and
  `integration/talos/artifact/` executable resident helpers, checked linking,
  external-engine execution, and artifact packaging.
- **Validation & Differential Testing:** `Fir/Validation/`, `bugs/`,
  `integration/lcnf-c-wasm/`, and real-program sweeps (including `lean-zip`,
  `con-leche`, and `fir-selfhost`).

All tracks consume the same impure runtime, observations, Wasm ABI, symbolic
instruction/module surface, and selected concrete layouts. Isolate any shared
contract change in its own commit and land it via `main` before dependent work
continues.

## Concurrent emitter and proof pipeline

Emitter and proof tracks proceed concurrently rather than alternating leases on
one worktree:

```text
Emitter: implement and test helper N ── handoff ──> Talos Proofs: prove helper N
Emitter: implement helper N+1        ─────────────> runs concurrently
```

Synchronization states are `generation-ready`, `contract-proved`, and
`linked/accepted`. A handoff includes the helper signature, source commit,
contract base, artifact digest, exact checks, and known proof preconditions.

[`coordination/STATUS.md`](../coordination/STATUS.md) records active owners and
leases; **Verso Blueprint** (`blueprint/`) is the single source of truth for
theorem status and open obligations.

## Integration criteria

A slice is ready when it is narrowly scoped, its worktree is clean, all
required checks pass, semantic assumptions are explicit, and possible
discrepancies have bug cards. Keeping `main` green takes precedence over
landing incomplete work early.
