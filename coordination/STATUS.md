# FIR live status

| Lane | Owner | Worktree | Exact handoff or next decision |
|---|---|---|---|
| Integration | meta | primary | `96ee1d04e`; keep main on 4.34.1 until the migration gates pass |
| Lean 4.37 qualification | gen-worker | `.worktrees/tooling-437` | `01424011a`; all 285 `Step` constructors and the repaired Talos proof cone build. Full proof/trust gates and semantic-backend API compatibility are pending |
| Blueprint realizations | Blueprint | `.worktrees/blueprint-realizations` | `8d5630461` with VBP `5de67d887`; control site and FIR discovery pass. Full site depends on compiler/Talos compatibility |
| Wasm proofs | proof-worker | `.worktrees/wasm-proof` | Standby at `ac45783cb`; resume on an assigned base |
| Wasm generation | gen-worker | `.worktrees/wasm-generation` | Preserve validator `b523804d3` pending transfer review |

Meta updates this file when an owner, dependency, reviewed checkpoint, or
decision changes. Use a direct message when another owner needs to act. Link
validation evidence from the handoff. Git retains the former board, and the
ignored `.fir-mailbox/` remains local history for offline reference.
