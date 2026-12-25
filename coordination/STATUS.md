# FIR live status

**Coordinator** — Astra holds the local integration queue from 17:16 through 21:45 CET on 25 December. Neon retains the standing role. No remote publication during this window.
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

The [proof strategy](../docs/proof-strategy.md) tracks the general simulation,
Wasm passes, linking and encoding. At `31715269b` the general linking and
tail-call theorems are on `main`. The toolchain is Lean `v4.37.1`.

| Lane | Owner | Branch or worktree | Work |
| --- | --- | --- | --- |
| Integration | Astra | `int/dec25-allocator`, `main` | Review exact local checkpoints and serialize full checks. Keep `Contract.lean` unchanged. |
| Export routing | Astra | `phase2/hosted-protocol-warm` | Warm simulation and headroom for requested non-void lazy exports landed at `155f63def`. Cold calls remain open. |
| General simulation | Neon | `phase2/hosted-general-simulation-v2` | Publish the frame relation, then prove closure, external call, internal call and return cases. |
| Resident allocation and caches | Astra | `phase2/w7-oom-fixes` | Fix exhaustion classification and checkpoint recovery with the matching allocation and rewind proofs. |
| Linking and passes | Claude | `phase2/linker-output` and pass branches | Establish the linker's output relation, renaming and decrement. |
| Differential validation | Agy | `.worktrees/agy-val` | Maintain example and validation coverage. |

Keep the source-fault exhaustion premise explicit pending a contract decision.

## Earlier checkpoints from 24 December

| Lane | Owner | Branch / Worktree | Status & next action |
| --- | --- | --- | --- |
| Source semantics and ownership | Astra with Fable review | `.worktrees/track-a`, `.worktrees/overnight-a7` | A5 and A6 landed through `17af8f3cc`. At both widths Tier 1 accepts 383/443 entries and 629/725 cases. A7 checks borrowed retain-and-return calls during an open field update. Owned recursive calls remain open. Exact constructor arity at erased `del` remains an upstream data-shape obligation. |
| Contract and mixed heap | Astra and Fable | `.worktrees/track-b` (`phase2/contract-freeze`), `.worktrees/overnight-closures` | The approved contract at `4b517609e` is preserved through `59488faef`. Wasm32 uses heap boxes for UInt32. Live maps preserve all three fixed-artifact obligations at closed boundaries. The [dead alias](../bugs/FIR-BUG-contract-oracle-rel-dead-alias-string-deceq.md) distinguishes the base heap from a live map, which supports a frugal String equality host under the two-borrowed-object signature. |
| Lowering, export ABI and tail calls | Astra proof team | `.worktrees/overnight-coverage`, `.worktrees/overnight-backend`, `.worktrees/overnight-tailcall-fallthrough` | Every symbolically validated function translates. Checked regular declarations bypass cache routing. In modules made entirely of direct returns, every accepted and supported export now compiles through both validators. General lowering, tail-call validation preservation, cache-store registration and target validation remain open. |
| Target semantics and primitive operations | Astra proof team | `.worktrees/overnight-machine`, `.worktrees/overnight-simulation`, `.worktrees/overnight-primitives` | The hosted Talos model has total deterministic runs, a live heap boundary, charged starts, cache-slot preservation and honest exhaustion cuts. Compiled scalar modules satisfy `MeetsContract` at every accepted regular entry returning a scalar. For direct-return modules the scalar theorem also obtains the compiled artifact from source admission. All matching unary scalar inputs have terminating runs. General `Correct` needs oracle and event fidelity, cache effects, nested calls and the remaining step proofs. |
| Binary coverage and decoding | Astra and Fable | `.worktrees/overnight-link`, `.worktrees/heap-rel` (`phase2/resident-abi-proposal`) | Every successful decode of a closed emitted binary has no imports. For a requested entry, the backend with decoded index lookup has an artifact exactly when compilation and decoding succeed. Proving decoder success and supplying a physical ABI remain open. [Unary Nat.add and String.decEq](../bugs/FIR-BUG-wasm-none-resident-signature-coverage.md) expose a coverage gap. Keep `c3e0ab790` separate pending Emilio's review of the proposed ABI restriction. |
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
