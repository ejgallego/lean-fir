# FIR v2 compiler correctness Blueprint

This Verso Blueprint is the **single source of truth** for FIR v2 compiler
correctness status, open proof obligations, and the five proof-strategy counts
defined in [docs/proof-strategy.md](../docs/proof-strategy.md). It presents the
proof as a bottom-up `autoDeps := true` DAG with `strictResolve := true`
guiding parallel proof development toward `compiler-v2-refinement` for Pure
Wasm32 (`bits32`) while keeping `Fir/LeanIR/` and `Fir/Compiler/Target.lean`
parametric in `WordSize` for future `arm64` and `x86_64` backends.

Pre-reset Blueprint history (1,240 Lean files / 1,891 labels) is preserved at
Git tag `archive/pre-phase0-main`.

Start with the [High-Level Overview of FIR](FirBlueprint/Chapters/Overview.lean),
the [introduction](FirBlueprint/Chapters/Introduction.lean),
[literature rationale](FirBlueprint/Chapters/Literature.lean), and
[word-size & source machine](FirBlueprint/Chapters/ArchAndSemantics.lean), then
follow the [parallel Codex proof frontier](FirBlueprint/Chapters/UnifiedFrontier.lean).

## Build

From the FIR root:

```sh
make blueprint
make blueprint-targets
```

`make blueprint` prepares the worktree-local Talos overlay, runs `vbp discover`
and `vbp build`, verifies the `program-instance` queue (`proof_swarm.py queue --all`),
and checks all generated links and redirects (`check-site.py`).

`make blueprint-targets` runs unit tests for `proof_swarm.py` and
`audit_blueprint_axioms.py`, builds and audits all non-draft modules under
`FirBlueprint/Targets/` (`V2Core.lean`, allowing only standard Lean kernel
axioms `propext`, `Classical.choice`, `Quot.sound`), and executes `Tests/*.lean`
(`Tests/V2Contract.lean`). `FirBlueprint/Targets/Admission.lean` is retained
strictly as an isolated draft-hole VBP fixture (`BP-FIR-02`).

## Proof swarms and retirement

From a built site (`make blueprint`), draft a mathematical assignment from any
direct proof citation of `compiler-v2-refinement`:

```sh
python3 scripts/proof_swarm.py brief bits32-vertical-slice \
  --case 'End-to-end 5-behavior vertical slice' \
  --domain 'Compiled bits32 entry with return, silent loop, I/O, refusal, and heap limit' \
  --consumer 'ArtifactRefines and NoExhaustionWithinHeadroom' \
  --evidence 'kernel-checked proof + lcnf-c-wasm differential match'
```

Query the live five proof-strategy counts (+ `Covers`) and active
`program-instance` review controls directly from the built Blueprint:

```sh
python3 scripts/proof_swarm.py counts --with-totals
python3 scripts/proof_swarm.py queue --all
lake -d blueprint exe vbp query frontier compiler-v2-refinement
```

Every non-zero open obligation carries one of the five strategy-count tags
(`count-1-steps`, `count-1-hypotheses`, `count-2-passes`, `count-3-helpers`,
`count-3-hypotheses`) or `count-covers`. Closing an obligation attaches its
proved Lean declaration via `(lean := "...")`, which automatically flips the
node to complete in VBP and drops the live count by 1.

Every fixed-program control node carries `program-instance` plus one review
stage (`retire-after-return`, `retire-after-linking`, or `retain-control`).
