# FIR live status

| Lane | Owner | Worktree | Exact handoff or next decision |
|---|---|---|---|
| Integration | meta | `.worktrees/integration-4.37-realizations` | Cycle 0 exact-head validation; `main` stays at `271b428a` on 4.34.1 until final sign-off |
| Lean 4.37 qualification | gen-worker | `.worktrees/tooling-437` | `a0c6225de`; corpus and strict Talos/trust passed on the tooling stack. Artifact validation stops in `Fir.Wasm.Emit.SourceExamples` |
| Blueprint realizations | Blueprint | `.worktrees/blueprint-realizations` | `3246128ea` with VBP `5de67d887`; full generation and 729/729 persisted entries passed. Preserve this checkpoint for the authored-frontier follow-up |
| Wasm proofs | proof-worker | `.worktrees/wasm-proof` | Standby at `ac45783cb`; resume on an assigned base |
| Wasm generation | gen-worker | `.worktrees/wasm-generation` | Preserve validator `b523804d3` pending transfer review |

Meta updates this file when an owner, dependency, reviewed checkpoint, or
decision changes. Use a direct message when another owner needs to act. Link
validation evidence from the handoff. Git retains the former board, and the
ignored `.fir-mailbox/` remains local history for offline reference.
