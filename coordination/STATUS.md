# FIR live status

| Lane | Owner | Worktree | Exact handoff or next decision |
|---|---|---|---|
| Lean 4.37 RC1 cutover | meta | `.worktrees/integration-4.37-realizations` | Exact combined gating is required before the approved local-only fast-forward. `main` remains `271b428a` on 4.34.1 until then. |
| Blueprint realizations | Blueprint | `.worktrees/blueprint-realizations` | C1 `3a8df93cf` and C2 NatFragment chapters `2a50cab72` passed on VBP `75668a78`. Keep both sites and the recorded transition. |
| Wasm proof and artifact integration | meta | `.worktrees/integration-4.37-realizations` | Resident and boxing proof replays and their exact inventory reductions are staged. Independently recheck both source-invariant exports and the full Chrome gate on the combined head. |
| Blueprint build tooling | Sol-MakefileBlueprint | `.worktrees/sol-makefile-blueprint` | Prepared `e38ae5630` for focused review; avoid an overlapping writer. |
| Tier 2 fragment | Sol-Tier2-Acceptance | `.worktrees/sol-t2-acceptance` | Separate static acceptance work; not part of the RC1 cutover. |

Meta updates this file when an owner, dependency, reviewed checkpoint, or
decision changes. Use a direct message when another owner needs to act. Link
validation evidence from the handoff. Git retains the former board, and the
ignored `.fir-mailbox/` remains local history for offline reference.
