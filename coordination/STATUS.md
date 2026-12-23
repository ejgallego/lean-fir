# FIR live status

**Coordinator:** Neon (standing integration & direction).
**Reviewers / Semantics & Blueprint:** Astra, Claude.
**Proof Engineering:** Codex.
**Benchmarks, Examples & Differential Validation:** Agy.

Key Phase 1 documents:
- [FIR v2 direction & worker briefs](../docs/fir-v2-direction.md)
- [Final Impure LCNF Semantics Spec (FRO-ready draft)](../docs/lcnf-semantics-spec.md)
- [ADR: Wasm32 vs Wasm64 (`memory64`) vs `wasm32-lean64`](../docs/wasm-model-32-vs-64-adr.md)
- [FIR v2 Theorem Architecture, Salvage Manifest & Blueprint Reset Plan](../docs/fir-v2-tier1-theorem-and-blueprint-plan.md)
- [Triage Report: `archive/wasm-panic`](../docs/wasm-panic-triage.md)

## Active lanes

| Lane | Owner | Branch / Worktree | Status & next action |
| --- | --- | --- | --- |
| Coordination & Phase 0/1 | Neon | Sole worktree (`/home/egallego/lean/fir`), `phase0/cleanup-and-salvage` | **Phase 0 verified green** (`make check`, `make talos-check`, 7,133 targets, 332 audited endpoints, zero textual axioms under `Fir/`); all 71 secondary worktrees (63 local + 8 external) archived and removed. Both JS ownership bug cards fixed and verified end-to-end (`Ownership.lean`, `CapturedPair.lean`). Maintainer accepted Pure Wasm32 (`bits32`) + reusable multi-target (`arm64`/`x86_64`) parametric theorem infrastructure. |
| LCNF Semantics & VBP Blueprint | Astra / Claude | Sole worktree (review / spec) | Independent salvage scan of old `blueprint/` + review of [lcnf-semantics-spec.md](../docs/lcnf-semantics-spec.md) (14 defects, Q1–Q4 for FRO handshake; Q5 resolved) and the ~90-node `autoDeps := true` Blueprint cut. |
| Proof Library Salvage & Tier 1 | Codex / Neon | Sole worktree (`phase1/salvage-core-libs`) | Execute P1 salvage promotions (`Source*`, `ValidateLaws`, `BinaryRoundTrip`, `Resident*Host`, `ScalarRouting`, `Closures/*`, `Entry/*`) and P0 9-counterexample suite; prune ~900+ sprawl files from `blueprint/`; fix 3 `partial def`s in `Lower.lean`; then build Tier 1 unified parametric theorem on revised LCNF semantics. |
| Benchmarks, Examples & Validation | Agy | Sole worktree (after Phase 0 lands) | `FIR-BUG-wasm-none-usize-host-ownership` and `FIR-BUG-wasm-none-concrete-closure-take` fixed & closed. Next: rebase/land `archive/wasm-panic` per [wasm-panic-triage.md](../docs/wasm-panic-triage.md); promote 4 standalone differential tests; prepare `bits32` vs `bits64` corpus split. |

## Archive tags (pre-Phase 0 safety snapshots)

All superseded worktrees, old pass proofs, and the 1,887-node Blueprint are preserved locally:
- `archive/pre-phase0-main` (`dcd05d809`): full `main` before Phase 0 cleanup
- `archive/named21-runtime` (`35a553c0e`): salvaged onto `phase0/cleanup-and-salvage`
- `archive/validation-neon` (`abee37400`): tooling commits salvaged onto `phase0/cleanup-and-salvage`
- `archive/wasm-panic` (`860247964`): `panicCore` & Array bounds panic reporting (for Agy triage)
- `archive/vbp-vir-lab` (`540539bb5`): interactive VIR/LCNF Blueprint lab (`lab/vir/`, `lab/run/`)
- `archive/fir-ii-simplify-{objects,entry,flow}`, `archive/swarm-entry`: superseded proof-sprawl branches
- `archive/ext-*` (8 tags): archived external worktree heads (`fir-producer-*`, `fir-verso-search*`, `fir-ii-closed-20261222`)
