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
| Coordination & Architecture | Neon (`fir/coord_agy`) | `/home/egallego/lean/fir`, `main` (`v4.37.0-rc2`) | **Phase 2 active.** Staying on `v4.37.0-rc2` until `v4.38.0` final + `verso-blueprint` `v4.38.0` ship. FRO's upstream LCNF semantics are still stabilizing, so FIR builds its standalone `WordSize`-parametric Final Impure LCNF semantics (`Fir/LeanIR/Spec/`) cleanly decoupled at `saveImpure`/`EmitC.lean` (FIR preserves all Final Impure LCNF panics; FRO upstream trace covers public I/O only). Coordinating parallel Track A, Track B, and Validation lanes below. |
| Track A: Final Impure LCNF Spec & Checker | Astra (`fir/astra_codex`) + Fable (`fir/advisor_claude`) review | `.worktrees/track-a` (`phase2/track-a-lcnf-spec`) | **Dispatched.** Implementing standalone `Fir/LeanIR/Spec/{Model,Check,Step,HeapWF,Tests}.lean`: `WordSize`-parametric values/heap (`frozen : Bool`, byte-addressed `scalarBytes`, no raw `reset`/`reuse`), exclusivity policy + concrete `INT_MAX = 2^31 - 1` sticky RC, 6 `DeclInitClass`es, sound executable `TypedImpureProgram` checker tested across all 439 corpus entries, and existential ghost open-slot `HeapWF`. |
| Track B: Pure Wasm32 (`bits32`) Architecture & Migration | Neon/Codex worker + Fable (`fir/advisor_claude`) audit | `.worktrees/track-b` (`phase2/track-b-wasm32`) | **Dispatched.** Phase B1: Pure Wasm32 (`arch = .bits32`) layout, sticky-RC (`INT_MAX = 2^31 - 1`), and `Fir/Wasm/Concrete/` cutover plan/modules without touching `ResidentArray`/`ResidentFallback` until Agy's `archive/wasm-panic` lands. |
| Validation, `wasm-panic` & Differential Oracle | Agy (`fir/neon_agy`) | `.worktrees/agy-val` (`phase2/agy-wasm-panic-and-oracle`) | **Dispatched.** Rebase/land `archive/wasm-panic` (`860247964`) per [wasm-panic-triage.md](../docs/wasm-panic-triage.md) (drop 3 stale lane-snapshot commits, wire `scripts/fir-binaryen-dir.sh` in `check.sh`); add `ExpandResetReuse` preserved-scalar + omitted self-`oset` differential test; wire `integration/lcnf-c-wasm/` as `bits32` oracle. |

## Archive tags (pre-Phase 0 safety snapshots)

All superseded worktrees, old pass proofs, and the 1,887-node Blueprint are preserved locally:
- `archive/pre-phase0-main` (`dcd05d809`): full `main` before Phase 0 cleanup
- `archive/named21-runtime` (`35a553c0e`): salvaged onto `phase0/cleanup-and-salvage`
- `archive/validation-neon` (`abee37400`): tooling commits salvaged onto `phase0/cleanup-and-salvage`
- `archive/wasm-panic` (`860247964`): `panicCore` & Array bounds panic reporting (for Agy triage)
- `archive/vbp-vir-lab` (`540539bb5`): interactive VIR/LCNF Blueprint lab (`lab/vir/`, `lab/run/`)
- `archive/fir-ii-simplify-{objects,entry,flow}`, `archive/swarm-entry`: superseded proof-sprawl branches
- `archive/ext-*` (8 tags): archived external worktree heads (`fir-producer-*`, `fir-verso-search*`, `fir-ii-closed-20261222`)
