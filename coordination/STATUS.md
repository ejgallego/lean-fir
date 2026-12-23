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
- [Verified Compiler Literature & Architectural Rationale](../docs/compiler-verification-literature.md)
- [Triage Report: `archive/wasm-panic`](../docs/wasm-panic-triage.md)

## Active lanes

| Lane | Owner | Branch / Worktree | Status & next action |
| --- | --- | --- | --- |
| Coordination & Architecture | Neon (`fir/coord_agy`) | Sole worktree (`/home/egallego/lean/fir`), `main` | **Phase 0 + Phase 1A + hardened CompCert/CakeML contract (`Target.lean`, `TargetProbes.lean`, `Arch.lean`, `ValidateLaws.lean`) + Phase 1C Blueprint reset ALL verified green on `main`.** Blueprint reset from 1,240 files / 1,891 labels / ~950 MB to **10 chapters / 67 nodes / 29 MB** with `set_option verso.blueprint.autoDeps true` across all formal chapters and verified cross-chapter automatic dependency inference. Ready to dispatch parallel Codex workers along `UnifiedFrontier.lean` Tracks A–D once Henrik responds on FRO Q1–Q3 & `tests/verif/Verif/runtime/RC.lean`. |
| LCNF Semantics & VBP Review | Astra (`fir/astra_codex`) / Fable (`fir/advisor_claude`) | Sole worktree (read-only review) | Round-1 & round-2 reviews completed and incorporated (`ArtifactRefines` without `isSafe` shortcut, run-indexed `ValidCut`, `INT_MAX = 2^31 - 1` sticky RC, existential ghost open-slot `HeapWF`, 12-way `ImpureType.ofExpr?`). Standing by for Track A semantics PR review & Henrik FRO sync. |
| Proof Engineering (Parallel Frontier) | Codex | Sole worktree / frontier branches | Ready to dispatch off `UnifiedFrontier.lean` (`python3 scripts/proof_swarm.py brief <branch> ...`): Track A (`v2-parametric-runtime`, `typed-impure-program-checker`), Track B (`wasm32-layout-without-promoted-tag`, `wasm32-sticky-rc-runtime`), Track C (`bits32-vertical-slice` → `tier1-core-refinement`), Track D (`tier2-boxed-closure-refinement` → `tier3-binary-end-to-end`). |
| Benchmarks, Examples & Validation | Agy | Sole worktree | JS ownership bugs closed (`5e51afe19`). Next: rebase/land `archive/wasm-panic` per [wasm-panic-triage.md](../docs/wasm-panic-triage.md); add `ExpandResetReuse` preserved-scalar differential test; wire `lcnf-c-wasm` as the `bits32` differential oracle & split `Fir/Validation/Corpus.lean` into `bits32` vs `bits64`. |

## Archive tags (pre-Phase 0 safety snapshots)

All superseded worktrees, old pass proofs, and the 1,887-node Blueprint are preserved locally:
- `archive/pre-phase0-main` (`dcd05d809`): full `main` before Phase 0 cleanup
- `archive/named21-runtime` (`35a553c0e`): salvaged onto `phase0/cleanup-and-salvage`
- `archive/validation-neon` (`abee37400`): tooling commits salvaged onto `phase0/cleanup-and-salvage`
- `archive/wasm-panic` (`860247964`): `panicCore` & Array bounds panic reporting (for Agy triage)
- `archive/vbp-vir-lab` (`540539bb5`): interactive VIR/LCNF Blueprint lab (`lab/vir/`, `lab/run/`)
- `archive/fir-ii-simplify-{objects,entry,flow}`, `archive/swarm-entry`: superseded proof-sprawl branches
- `archive/ext-*` (8 tags): archived external worktree heads (`fir-producer-*`, `fir-verso-search*`, `fir-ii-closed-20261222`)
