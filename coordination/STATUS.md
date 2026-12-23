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
| Coordination & Architecture | Neon (`fir/coord_agy`) | `/home/egallego/lean/fir`, `main` (`3fb5f226b`, `v4.37.0-rc2`) | **Phase 2 major milestones landed on `main`:** Track A1 (`d9dff1987`), Track A2+A2.1 (`3fb5f226b`, conditional `v2-step-accounting` + borrowed array results + `publicBehavior`), Track B0 (`c7a55e804`), Track B1 (`8a216bd2c`), Track B2 (`0316b35f4`, sticky RC), **Track B3 (`32fec29bb`, atomic Pure Wasm32 word-size flip across 99 files — `make check`, `make talos-check`, `artifact/check.sh` ALL green!)**, Milestone V1 (`699d28038`), Milestone V2 (`bad63014a`). Wired 6 newly proved nodes into the `autoDeps := true` Blueprint (`v2-parametric-runtime`, `v2-ghost-open-slot-heapwf`, `v2-sticky-rc-semantics`, `typed-impure-program-checker`, `v2-step-accounting`, `wasm32-sticky-rc-runtime`). |
| Track A: Final Impure LCNF Spec & Soundness | Astra (`fir/astra_codex`) + Fable (`fir/advisor_claude`) review | `.worktrees/track-a` (`phase2/track-a-a3-soundness`) | **A1 (`d9dff1987`) & A2.1 (`3fb5f226b`) landed on `main`; A3 active.** Synthesizing code-and-environment-indexed live ownership judgment discharging `StepUse` + progress unconditionally (`v2-source-preservation`) and defining run-to-`Behavior` relation for Track C. |
| Track B: Pure Wasm32 (`bits32`) Cutover | Neon subagents + Fable (`fir/advisor_claude`) audit | `.worktrees/track-b` (`phase2/track-b-wasm32`) | **B0, B1, B2, B3 ALL landed on `main` (`32fec29bb`)!** Next: **Track B5** (bridge `Fir/LeanIR/Spec/` values/heap → `Concrete` for the vertical-slice op set) → **Track C (`bits32-vertical-slice`)**, followed by **B4** (`PromotedTag` removal, heap-boxed `UInt32`, small-`Int` range). |
| Validation, `wasm-panic` & Differential Oracle | Agy (`fir/neon_agy`) | `.worktrees/agy-val` (`phase2/agy-v3-vertical-slice`) | **V1 (`699d28038`) & V2 (`bad63014a`) landed; V3 running.** Fixing `package-pretty-format.sh:44` Binaryen resolver + freezing & oracle-checking the minimal 5-behavior `bits32-vertical-slice` Lean program fixture under `integration/lcnf-c-wasm/`. |

## Archive tags (pre-Phase 0 safety snapshots)

All superseded worktrees, old pass proofs, and the 1,887-node Blueprint are preserved locally:
- `archive/pre-phase0-main` (`dcd05d809`): full `main` before Phase 0 cleanup
- `archive/named21-runtime` (`35a553c0e`): salvaged onto `phase0/cleanup-and-salvage`
- `archive/validation-neon` (`abee37400`): tooling commits salvaged onto `phase0/cleanup-and-salvage`
- `archive/wasm-panic` (`860247964`): `panicCore` & Array bounds panic reporting (for Agy triage)
- `archive/vbp-vir-lab` (`540539bb5`): interactive VIR/LCNF Blueprint lab (`lab/vir/`, `lab/run/`)
- `archive/fir-ii-simplify-{objects,entry,flow}`, `archive/swarm-entry`: superseded proof-sprawl branches
- `archive/ext-*` (8 tags): archived external worktree heads (`fir-producer-*`, `fir-verso-search*`, `fir-ii-closed-20261222`)
