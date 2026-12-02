# FIR live status

| Lane | Owner | Worktree | Exact handoff or next decision |
|---|---|---|---|
| Lean 4.37.0-rc1 | meta | primary / `.worktrees/integration-4.37-realizations` | Local cutover landed at `799b36364` after the repository, Talos/trust, artifact/browser and Blueprint gates. Remote publication requires separate approval. |
| Blueprint realizations | Blueprint | `.worktrees/blueprint-realizations` | Cycle 1 fixed Nat.add and UInt64 proofs and Cycle 2 universal NatFragment are checked on VBP `75668a78`. Preserve the exact BEFORE/AFTER reports. `make blueprint` generates the site and verifies persisted data and reader links. |
| Wasm proof and artifact integration | meta | `.worktrees/integration-4.37-realizations` | The two public source-invariant exports have an empty generated-native inventory; the exact-set audits still check all 332 endpoints. |
| Tier 2 fragment | Sol-Tier2-Universal | `.worktrees/sol-t2-preservation` | CoreFragment has end-to-end proofs for the option-pair and encoded-list length examples. An erased-field projection refutes preservation from static admission alone; the universal theorem under `AllObjectFields` is separate work. |

Meta updates this file when an owner, dependency, reviewed checkpoint, or
decision changes. Use a direct message when another owner needs to act. Link
validation evidence from the handoff. Git retains the former board, and the
ignored `.fir-mailbox/` remains local history for offline reference.
