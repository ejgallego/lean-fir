# FIR live status

| Lane | Owner | Worktree | Exact handoff or next decision |
|---|---|---|---|
| Lean 4.37.0-rc1 | meta | primary / `.worktrees/integration-4.37-realizations` | Local cutover landed at `799b36364` after the repository, Talos/trust, artifact/browser and Blueprint gates. Remote publication requires separate approval. |
| Blueprint realizations | Blueprint | `.worktrees/blueprint-realizations` | Cycles 1–3 are checked on VBP `75668a78`, including six complete CoreFragment labels. Preserve the exact BEFORE/AFTER reports. `make blueprint` generates the site and verifies persisted data and reader links. |
| Wasm proof and artifact integration | meta | `.worktrees/integration-4.37-realizations` | None of the 332 exact-set audited endpoints depends on non-standard axioms. The resident-linker traversal and tail-call detection changes make the Nat.add path reducible in the kernel; the standalone immediate-path theorem still has explicit link, adaptation and export-shape premises. Discharging those premises is a separate checkpoint. |
| Tier 2 fragment | meta | `.worktrees/integration-4.37-realizations` | CoreFragment preservation is proved for successful, budgeted execution on related inputs satisfying `AllObjectFields`, with option-pair and encoded-list length instances. The Blueprint pairs it with the refutation of preservation from static admission alone. |
| Tier 3 fragments | meta | `.worktrees/integration-4.37-realizations` | JoinFragment proves acceptance and preservation of successful, budgeted join-point execution under `AllObjectFields` and the related-input premises. ScalarFragment proves the UInt64 boxing round trip and Bool branch examples and checks three limits of generalization; universal scalar preservation is separate. |

Meta updates this file when an owner, dependency, reviewed checkpoint, or
decision changes. Use a direct message when another owner needs to act. Link
validation evidence from the handoff. Git retains the former board, and the
ignored `.fir-mailbox/` remains local history for offline reference.
