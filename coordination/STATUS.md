# FIR live status

**Coordinator** — Neon retains the standing role and resumes the integration queue at 21:45 CET on 25 December. Astra covers local fast-forwards from 17:16 until then. Remote publication remains with the maintainer.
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
| Integration | Neon | `main` | Resume after the 25 December local handoff. The shared contract is unchanged. |
| Hosted exports | Astra and Neon | `phase2/hosted-protocol-routed-adapt` | Regular and requested slotted nonvoid entries are covered in both hosting modes at `9d7d25b11`. |
| Resident allocation and caches | Astra | `phase2/w7-oom-fixes` | Exhaustion markers and rewind recovery landed at `5e5e66f58`. Warm binary starts still need a model decision. |
| Linking and passes | Claude and Neon | `phase2/linker-output` and proof branches | Continue the resident operation proofs. The first closure comparison handles mismatches and a restricted persistent match at `0907be330`. |
| Differential validation | Agy | `.worktrees/agy-val` | Maintain example and validation coverage. |

## 25 December integration

- `compiled_meetsContract_of_nonvoid_protocol` uses the compiled ABI and ownership checker to select regular calls or requested lazy exports with a slot. The source oracle must be admissible and related to the target host. Both cold and warm execution are covered. Only cached names must exclude simple ground initializers. The proof derives intermediate adaptation across direct self-tail rewriting.
- `Internal.binaryMeetsContract_internal_protocol` covers regular nonvoid entries with no source imports, including recursion. It takes the hosted and typed binary artifacts and acceptance. Both oracles are unrestricted.
- `binaryArtifactRefines_regular_runtime` additionally covers runtime-only imports given empty initializers, the linker layout and the resident operations. Binary headroom remains open on this larger domain.
- At a cache-free binary start, closure mismatches need a live argument and the emitted matcher. A positive first comparison also needs persistence and the original take helper. Linking can rewrite that helper for object captures. See the [exclusive closure discrepancy](../bugs/FIR-BUG-wasm-none-closure-application-recycle-mismatch.md).
- Keep [binary warm starts](../bugs/FIR-BUG-wasm-none-binary-model-warm-cache.md), [unslotted lazy persistence](../bugs/FIR-BUG-wasm-none-unslotted-closed-lazy-persist.md) and [operation order after routing](../bugs/FIR-BUG-wasm-none-cached-export-operation-order.md) separate from the hosted contract on compiled, slotted exports.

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
