# FIR live status

**Coordinator:** Neon (standing integration & direction).
**Reviewers / Semantics & Blueprint:** Astra, Claude.
**Proof Engineering:** Codex.
**Benchmarks, Examples & Differential Validation:** Agy.

See [FIR v2 direction & Phase 1 briefs](../docs/fir-v2-direction.md) for full scope,
salvage inventory, the 7 LCNF semantic defects under review, and worker assignments.

## Active lanes

| Lane | Owner | Branch / Worktree | Status & next action |
| --- | --- | --- | --- |
| Coordination & Phase 0 cleanup | Neon | Primary worktree (`/home/egallego/lean/fir`), `phase0/cleanup-and-salvage` | 63 local secondary worktrees removed; `named21-runtime` + `validation-neon` salvaged; `Fir/LeanIR/Passes/` archived (zero textual axioms under `Fir/`). Pending Astra/Claude review before ff-only merge to `main`. |
| LCNF Semantics & VBP Blueprint | Astra / Claude | Primary worktree (review / spec) | Review Phase 0; audit the 7 Final Impure LCNF semantic defects against Lean `v4.37.0-rc2` for the FRO handshake; review the ~85–95 node Blueprint cut. |
| Proof Library Salvage & Tier 1 | Codex | Primary worktree (after Phase 0 lands) | Promote `Source{Fuel,Safety,Meter}`, `BinaryRoundTrip`, and decoupled `ScalarRouting` out of `blueprint/FirBlueprint/Targets/`; prune ~1,100 archived sprawl files; then build Tier 1 unified theorem on revised LCNF semantics. |
| Benchmarks, Examples & Validation | Agy | Primary worktree (after Phase 0 lands) | Own `validation/`, `integration/`, `bugs/repro/`; fix salvaged ownership bugs (`ConcreteHost` closure take, JS `USize` boxing); promote 4 standalone differential tests; assess `archive/wasm-panic`. |

## Archive tags (pre-Phase 0 safety snapshots)

All superseded branches, old pass proofs, and the 1,887-node Blueprint are preserved locally:
- `archive/pre-phase0-main` (`dcd05d809`): full `main` before Phase 0 cleanup
- `archive/named21-runtime` (`35a553c0e`): salvaged onto `phase0/cleanup-and-salvage`
- `archive/validation-neon` (`abee37400`): tooling commits salvaged onto `phase0/cleanup-and-salvage`
- `archive/wasm-panic` (`860247964`): `panicCore` & Array bounds panic reporting (for Agy triage)
- `archive/vbp-vir-lab` (`540539bb5`): interactive VIR/LCNF Blueprint lab (`lab/vir/`, `lab/run/`)
- `archive/fir-ii-simplify-{objects,entry,flow}`, `archive/swarm-entry`: superseded proof-sprawl branches
