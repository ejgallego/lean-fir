# FIR live operational roster

- **Integration coordinator:** `fir/coord_agy`.
- **Accepted `main`:** `d472c8a6c` + Blueprint/README sync (Lean `v4.37.1`, Talos `80644390de` + AGPL-3.0 Lean-module patch, `VersoBlueprint` `0721e601b`).
- **Single source of truth for theorem status & the five proof counts:**
  **Verso Blueprint** ([Overview](../blueprint/FirBlueprint/Chapters/Overview.lean),
  [UnifiedFrontier](../blueprint/FirBlueprint/Chapters/UnifiedFrontier.lean),
  `FirTalos.Linking.Joint.Gaps`, and `lake exe vbp query`).
  This file tracks live lane ownership and write leases only; see
  [AGENTS.md](../AGENTS.md#the-commandments) for the 11 Commandments and
  [docs/proof-strategy.md](../docs/proof-strategy.md) for the proof method.

## Active lanes

| Lane | Owner | Branch / Worktree | Write scope & focus |
| --- | --- | --- | --- |
| Coordination, Blueprint & Main integration | `fir/coord_agy` | `main` (`/home/egallego/lean/fir`) | `coordination/STATUS.md`, `AGENTS.md`, `README.md`, `blueprint/`, `main` fast-forward integration & Phase 1 landing gates |
| Phase 2 statement freeze (Draft v2) | Claude (`fir/advisor_claude`) | `phase2/compiler-statement` (`.worktrees/ownership-open`, Draft v2 `e61a044ef`; Theorem C 3-op feasibility `09e9312db`) | One-page `MainStatement.lean` + `MainStatementTests.lean` (frozen for single-pass Draft v2 review); `phase2/live-arguments @ 1572e2b9e` under Neon attack |
| Independent Draft v2 & proof review | Astra (`fir/astra_codex`) | `.worktrees/ac-nat-charge` (held `66293f0b8`, `9c0646b90`) | Single-pass Draft v2 review (`e61a044ef` + `09e9312db`); allocator/reserve branches held pending Phase 2 freeze |
| Validation & empirical attacks | `fir/neon_agy` + Agy falsifiers (`ef5b08af`, `20cd0be4`) | `.worktrees/agy-val`; falsifier worktrees (read-only) | Attacking `phase2/live-arguments @ 1572e2b9e` ("enough references"); Draft v2 checks #1–#3 completed |
| Lean module system & upstream Talos pin | Claude (`fir/modules_claude`) | `tooling/talos-upstream-pin` (`.worktrees/module-pilot`) | Upstream Talos pin update on isolated tooling branch (`phase2/talos-modules` landed on `main`) |
| x86-64 backend study | `fir/x64_coord_agy`, `fir/x64_codex`, `fir/x64_advisor_claude` | `study/x64-*` (`.worktrees/x64-*`) | Isolated in `integration/x64-study/` (no root or Wasm build changes) |

## Active holds & frozen boundaries

- **Commandments & sequential phases (`AGENTS.md`):** Phase 1 landings complete first (`semantics/fro-review`, `semantics/review-followup`, `LinkCoverageGeneral`, `ByteArray` writes / `lean-zip:deflateStored`, `talos-modules`, bug cards). Do NOT land statement/contract redesigns or allocator/emitter edits onto `main` until Phase 2 Draft v2 (`e61a044ef`) closes review and is explicitly approved by Emilio via one short RFC.

## Archive tags (pre-Phase 0 safety snapshots)

- `archive/pre-phase0-main` (`dcd05d809`), `archive/named21-runtime` (`35a53c0e`),
  `archive/validation-neon` (`abee37400`), `archive/wasm-panic` (`860247964`),
  `archive/vbp-vir-lab` (`540539bb5`), `archive/fir-ii-simplify-{objects,entry,flow}`,
  `archive/swarm-entry`, and `archive/ext-*` (8 external worktree snapshots).
