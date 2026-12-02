# FIR live status

| Lane | Owner | Worktree | Exact handoff or next decision |
|---|---|---|---|
| Lean 4.37.0-rc1 | meta | primary / `.worktrees/integration-4.37-realizations` | Local cutover landed at `799b36364` after the repository, Talos/trust, artifact/browser and Blueprint gates. Remote publication requires separate approval. |
| Blueprint realizations | Blueprint | `.worktrees/blueprint-realizations` | Cycle 1 fixed Nat.add and UInt64 proofs and Cycle 2 universal NatFragment are checked on VBP `75668a78`. Preserve the exact BEFORE/AFTER reports. `make blueprint` generates the site and verifies persisted data and reader links. |
| Wasm proof and artifact integration | meta | `.worktrees/integration-4.37-realizations` | None of the 332 exact-set audited endpoints depends on non-standard axioms. The standalone resident-linked Nat.add proof covers the immediate path under explicit link, adaptation and export-shape premises. |
| Tier 2 fragment | meta | `.worktrees/integration-4.37-realizations` | CoreFragment preservation is proved for successful, budgeted execution on related inputs satisfying `AllObjectFields`, with option-pair and encoded-list length instances. Static admission alone is refuted. Blueprint chapter wiring is separate. |

Meta updates this file when an owner, dependency, reviewed checkpoint, or
decision changes. Use a direct message when another owner needs to act. Link
validation evidence from the handoff. Git retains the former board, and the
ignored `.fir-mailbox/` remains local history for offline reference.
