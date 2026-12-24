# FIR live status

**Coordinator:** Neon (standing integration & direction).
**Reviewers / Semantics & Blueprint:** Astra, Claude.
**Proof Engineering:** Codex.
**Benchmarks, Examples & Differential Validation:** Agy.

Key Phase 1/2 documents:
- [FIR v2 direction & worker briefs](../docs/fir-v2-direction.md)
- [FRO ↔ FIR Handshake: Six Recommendations](../docs/fro-handshake-questions.md)
- [Final Impure LCNF Semantics Spec (FRO-ready draft)](../docs/lcnf-semantics-spec.md)
- [ADR: Wasm32 vs Wasm64 (`memory64`) vs `wasm32-lean64`](../docs/wasm-model-32-vs-64-adr.md)
- [FIR v2 Theorem Architecture, Salvage Manifest & Blueprint Reset Plan](../docs/fir-v2-tier1-theorem-and-blueprint-plan.md)
- [Verified Compiler Literature & Architectural Rationale](../docs/compiler-verification-literature.md)
- [Triage Report: `archive/wasm-panic`](../docs/wasm-panic-triage.md)

## Active lanes

| Lane | Owner | Branch / Worktree | Status & next action |
| --- | --- | --- | --- |
| Coordination & Architecture | Neon (`fir/coord_agy`) | `/home/egallego/lean/fir`, `main` (`41dd3ec57`, `v4.37.0-rc2`) | **Track C `bits32-vertical-slice` LANDED on `main` (`41dd3ec57`)!** Landed on `main`: Track A1+A2.1+A3 (`02ddcd7d0`, 443/443 corpus, `Executes`/`executes_unique`, `WellOwned.safe`), Track B0–B3 (`32fec29bb`, Pure Wasm32 flip across 99 files), Track B5 (`f3c730f4e`, `SpecBridge.lean` 3,928 LOC), **Track C1/C1.1 (`41dd3ec57`, Fable-reviewed `bits32-vertical-slice` instantiating `ArtifactRefines` + `NoExhaustionWithinHeadroom` + all 6 witnesses + `sliceValidCut_sound`, wired into `FirTalos.lean` default gate!)**, and Milestone V1+V2 (`bad63014a`). Blueprint updated with **9 newly formal v2 nodes** including `bits32-vertical-slice`, `v2-source-execution`, and `v2-ownership-soundness`. |
| Track A: Final Impure LCNF Spec & Ownership Checker | Astra (`fir/astra_codex`, rotated session `01a2a54a`) + Fable (`fir/advisor_claude`) review | `.worktrees/track-a` (`phase2/track-a-a4-ownership-checker`) | **A1, A2.1, A3 landed (`02ddcd7d0`); A4 active.** Applying Fable's `loans.patch` (`Backed` loans + `∀ p, ∃ dst` policy order), adding host-roots frame for borrowed entry params + literals/enum ctors, and building a total executable ownership checker sound into `WellOwned` across all 443 corpus entries. |
| Track B/C: Pure Wasm32 & Tier 1 Controls | Neon subagents + Fable (`fir/advisor_claude`) review | `.worktrees/track-b` (`phase2/track-b-wasm32`) | **B0–B3, B5, AND C1/C1.1 (`bits32-vertical-slice`) ALL landed on `main` (`41dd3ec57`)!** Next: **`control-reuse-preserved-scalar`** (end-to-end `ExpandResetReuse` preserved-scalar + omitted self-`oset` proof control on both exclusive and shared paths) + `TailCall.eliminateDirectSelfCalls` on `bits32-vertical-slice`! |
| Validation, `wasm-panic` & Differential Oracle | Agy (`fir/neon_agy`) | `.worktrees/agy-val` (`phase2/agy-v3-vertical-slice`) | **V1 (`699d28038`) & V2 (`bad63014a`) landed; V3 running.** Fixing `package-pretty-format.sh:44` Binaryen resolver + `bits32` `lcnf-c-wasm` vertical-slice differential oracle. |

## Archive tags (pre-Phase 0 safety snapshots)

All superseded worktrees, old pass proofs, and the 1,887-node Blueprint are preserved locally:
- `archive/pre-phase0-main` (`dcd05d809`): full `main` before Phase 0 cleanup
- `archive/named21-runtime` (`35a553c0e`): salvaged onto `phase0/cleanup-and-salvage`
- `archive/validation-neon` (`abee37400`): tooling commits salvaged onto `phase0/cleanup-and-salvage`
- `archive/wasm-panic` (`860247964`): `panicCore` & Array bounds panic reporting (for Agy triage)
- `archive/vbp-vir-lab` (`540539bb5`): interactive VIR/LCNF Blueprint lab (`lab/vir/`, `lab/run/`)
- `archive/fir-ii-simplify-{objects,entry,flow}`, `archive/swarm-entry`: superseded proof-sprawl branches
- `archive/ext-*` (8 tags): archived external worktree heads (`fir-producer-*`, `fir-verso-search*`, `fir-ii-closed-20261222`)
