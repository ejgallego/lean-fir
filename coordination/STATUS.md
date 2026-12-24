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
| Coordination & Architecture | Neon (`fir/coord_agy`) | `/home/egallego/lean/fir`, `main` (`1f46539e1`, `v4.37.0-rc2`) | **BOTH Track C controls (`bits32-vertical-slice` & `control-reuse-preserved-scalar`) AND Track A4 (`checkOwnership`) LANDED on `main` (`1f46539e1`)!** Blueprint now has **11 newly formal Phase 2 nodes** (including `v2-ownership-checker`, `bits32-vertical-slice`, and `control-reuse-preserved-scalar`). Next root deliverable: **Contract Freeze** (hardening `Target.lean` to bind `TargetBehaves` syntactically to `art.artifact`/`art.exportSymbol`, proving `ArtifactRefines.trans` for FRO, and freezing exact Lean `Prop` statements for `Tier1Refinement` and `CompilerV2Refinement` for Fable stress-testing & Emilio's line-by-line review before general Tier 1!). |
| Track A: Final Impure LCNF Spec & Tier 1 Ownership | Astra (`fir/astra_codex`, `01a2a54a`) + Fable (`fir/advisor_claude`) review | `.worktrees/track-a` (`phase2/track-a-a5-tier1-ownership`) | **A1–A4 landed (`bd7d4add3`); A5 active.** Adapting Fable's `recursion-and-loans.patch` + building `checkTier1Ownership` with CompCert safe-step preservation (`tier1_preservation`, keeping `Spec.step` `del` unguarded and documenting exact constructor arity on erased `del` for the FRO data-shape contract). |
| Track B/C: Contract Freeze → General Tier 1 & Track B4 | Neon subagents + Fable (`fir/advisor_claude`) review | `.worktrees/track-b` (`phase2/track-b-wasm32`) | **B0–B3, B5, C1/C1.1, AND C2 (`1f46539e1`) ALL landed on `main`!** Next: draft the **Contract Freeze** (incorporating all 5 of Fable's C1/C2 freeze points) for Fable + Emilio review; no more fixed-program controls! |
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
