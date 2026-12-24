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
| Coordination and integration | Neon (`fir/coord_agy`), temporary overnight cover by Astra (`fir/astra_codex`) | `main`, `.worktrees/overnight-integration` | Lean `v4.37.0-rc2` is pinned. Both retained controls use the shared machine proof. Integrate reviewed local checkpoints and keep remote publication separate. |
| Source semantics and ownership | Astra with Fable review | `.worktrees/track-a`, `.worktrees/overnight-a7` | A5 and A6 landed through `17af8f3cc`. At both widths Tier 1 accepts 383/443 entries and 629/725 cases. A7 checks borrowed retain-and-return calls during an open field update. Owned recursive calls remain open. Exact constructor arity at erased `del` remains an upstream data-shape obligation. |
| Contract and mixed heap | Astra and Fable | `.worktrees/track-b` (`phase2/contract-freeze`), `.worktrees/overnight-closures` | The approved contract at `4b517609e` is preserved through `59488faef`. Wasm32 uses heap boxes for UInt32. Live maps preserve all three fixed-artifact obligations at closed boundaries. The [dead alias](../bugs/FIR-BUG-contract-oracle-rel-dead-alias-string-deceq.md) distinguishes the base heap from a live map, which supports a frugal String equality host under the two-borrowed-object signature. |
| Lowering, export ABI and tail calls | Astra proof team | `.worktrees/overnight-coverage`, `.worktrees/overnight-backend`, `.worktrees/overnight-tailcall-fallthrough` | Supported direct returns produce validated functions. Successful lowering and supported hygiene supply scalar-chain bodies and unique local IDs. Cache routing needs a singleton result and matching cache store for each requested initializer. Unreachable stacks stay unreachable. General compilation success and validation through tail-call rewriting remain open. |
| Target semantics and primitive operations | Astra proof team | `.worktrees/overnight-machine`, `.worktrees/overnight-simulation`, `.worktrees/overnight-primitives` | Compiled modules of inline scalar chains satisfy all three fixed-artifact obligations for accepted regular entries with scalar results. The proof uses actual Talos runs and trapped-import cuts at arbitrary cursors with caller shares. Covered runtime keys and external imports satisfy the observation law. General cache updates, nested calls and a complete hosted target model remain open. |
| Binary coverage and decoding | Astra and Fable | `.worktrees/overnight-link`, `.worktrees/heap-rel` (`phase2/resident-abi-proposal`) | Every successful decode of a closed emitted binary has no imports. General successful decoding and coverage remain open. [Unary Nat.add and String.decEq](../bugs/FIR-BUG-wasm-none-resident-signature-coverage.md) expose a coverage gap. Keep `c3e0ab790` separate pending Emilio's review of the proposed ABI restriction. |
| Differential validation | Agy | `.worktrees/agy-val` | V1–V3 landed, including the Wasm32 reset/reuse comparison. Chrome Worker checks exercise 44 artifacts, including 17 compiled source cases. |

## Archive tags (pre-Phase 0 safety snapshots)

All superseded worktrees, old pass proofs, and the 1,887-node Blueprint are preserved locally:
- `archive/pre-phase0-main` (`dcd05d809`): full `main` before Phase 0 cleanup
- `archive/named21-runtime` (`35a553c0e`): salvaged onto `phase0/cleanup-and-salvage`
- `archive/validation-neon` (`abee37400`): tooling commits salvaged onto `phase0/cleanup-and-salvage`
- `archive/wasm-panic` (`860247964`): `panicCore` & Array bounds panic reporting (for Agy triage)
- `archive/vbp-vir-lab` (`540539bb5`): interactive VIR/LCNF Blueprint lab (`lab/vir/`, `lab/run/`)
- `archive/fir-ii-simplify-{objects,entry,flow}`, `archive/swarm-entry`: superseded proof-sprawl branches
- `archive/ext-*` (8 tags): archived external worktree heads (`fir-producer-*`, `fir-verso-search*`, `fir-ii-closed-20261222`)
