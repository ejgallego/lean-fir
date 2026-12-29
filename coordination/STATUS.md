# FIR live operational roster

- **Integration coordinator:** `fir/coord_agy` (Emilio reassigned 28 Dec 23:20 CET).
- **Accepted `main` & `origin/main`:** `ddbbbb2d9` (Lean `v4.37.1`, Talos `80644390de`, `VersoBlueprint` `0721e601b`).
- **Single source of truth for theorem status & the five proof counts:**
  **Verso Blueprint** ([Overview](../blueprint/FirBlueprint/Chapters/Overview.lean),
  [UnifiedFrontier](../blueprint/FirBlueprint/Chapters/UnifiedFrontier.lean),
  `python3 scripts/proof_swarm.py counts`, and `lake exe vbp query`).
  This file tracks live lane ownership and write leases only; see
  [docs/proof-strategy.md](../docs/proof-strategy.md) for the proof method.

## Active lanes

| Lane | Owner | Branch / Worktree | Write scope & focus |
| --- | --- | --- | --- |
| Coordination, Blueprint & Main integration | `fir/coord_agy` | `main` (`/home/egallego/lean/fir`), `chore/single-source-blueprint-cleanup` (`.worktrees/harness-cleanup`), staged `phase2/blueprint-e4eab1a99-sync` | `coordination/STATUS.md`, `AGENTS.md`, `blueprint/`, `main` fast-forward integration |
| Owned-arg signature gaps (final 2/5) | Claude (`fir/advisor_claude`) | `phase2/owned-args` (`.worktrees/container-limit`) | Closing `String.getUTF8Byte` and `Int.negSucc`/`Int.ofNat` in `Joint*` / `SignatureGaps.lean` |
| Wide-`Nat` & container zero-tail Talos proofs | Astra (`fir/astra_codex`) | `integration/ac-nat-gate`, `phase2/ac-*` (`.worktrees/ac-*`, `.worktrees/*-dec29`) | Wide-`Nat` private workspace (`Nat.{div,mod,pow}`), 64-bit shift, and Talos proofs for frozen container emitter `60aa5fa73` |
| Real-program `tableContract?` sweep & validation | Validation (`fir/neon_agy`) | `val/local-reuse-a2` (`.worktrees/agy-val`), `val/array-probe-wasm32-4b` (`782040081`) | `Check.tableContract?` sweep across `integration/examples`, `lean-zip`, `prettyM`, `lean-json`, `bv-bitblast`, `illuminate`, `con-leche`, and `fir-selfhost`; `tooling/array-probe` CI fix |
| General Stage-4 link coverage | Agy coverage worker | `phase2/link-coverage-general` | `Fir/Compiler/LinkCoverageGeneral.lean` (general core `Covers` + Stage-4 Gap 5 witness) |
| x86-64 backend study | `fir/x64_coord_agy`, `fir/x64_codex`, `fir/x64_advisor_claude` | `study/x64-*` (`.worktrees/x64-*`) | Isolated in `integration/x64-study/` (no root or Wasm build changes) |

## Frozen shared boundaries

- **Container cap & 8-byte tail-zeroing emitter (`phase2/container-cap-and-reuse-zeroing`, `60aa5fa73`):** emitter code frozen while Astra completes the matching Talos proofs.
- **Staged 18-family `JointAll` + Blueprint sync (`be117429f` / `04e4f6ea7`):** awaiting Claude's `phase2/owned-args` so we rebase once onto `main` together with `782040081` (`tooling/array-probe` CI fix).

## Archive tags (pre-Phase 0 safety snapshots)

- `archive/pre-phase0-main` (`dcd05d809`), `archive/named21-runtime` (`35a53c0e`),
  `archive/validation-neon` (`abee37400`), `archive/wasm-panic` (`860247964`),
  `archive/vbp-vir-lab` (`540539bb5`), `archive/fir-ii-simplify-{objects,entry,flow}`,
  `archive/swarm-entry`, and `archive/ext-*` (8 external worktree snapshots).
