# FIR live operational roster

- **Integration coordinator:** `fir/coord_agy`.
- **Accepted `main` & `origin/main`:** `9783432ed` (Lean `v4.37.1`, Talos `80644390de`, `VersoBlueprint` `0721e601b`).
- **Single source of truth for theorem status & the five proof counts:**
  **Verso Blueprint** ([Overview](../blueprint/FirBlueprint/Chapters/Overview.lean),
  [UnifiedFrontier](../blueprint/FirBlueprint/Chapters/UnifiedFrontier.lean),
  `FirTalos.Linking.Joint.Gaps`, and `lake exe vbp query`).
  This file tracks live lane ownership and write leases only; see
  [docs/proof-strategy.md](../docs/proof-strategy.md) for the proof method.

## Active lanes

| Lane | Owner | Branch / Worktree | Write scope & focus |
| --- | --- | --- | --- |
| Coordination, Blueprint & Main integration | `fir/coord_agy` | `main` (`/home/egallego/lean/fir`), `fix/ofbitvec-dec` (`.worktrees/harness-cleanup`) | `coordination/STATUS.md`, `AGENTS.md`, `blueprint/`, `main` fast-forward integration, `UInt{8,32,64}.ofBitVec` emitter + `FirTalos` fix |
| New main statement & ownership-free proofs | Claude (`fir/advisor_claude`) | `phase2/compiler-statement` (`.worktrees/ownership-open`, `173cd3638`) | Change (1) released external arguments go wrong in `Spec`, Change (3) `ValidCut` unsatisfied-request condition (after Change 2), first ownership-free `Array.push` proof (all on branches; no `Contract.lean` landings yet) |
| Wide-`Nat` temporary-block charge & proofs | Astra (`fir/astra_codex`) | `phase2/ac-nat-charge` (`.worktrees/ac-nat-charge`), `phase2/ac-divmod` (`.worktrees/ac-divmod`) | Change (2) `Contract.reservedBytes` temporary-block charge for `Nat.{div,mod,pow}` + Option B bound |
| `ByteArray` write table entries (`emptyWithCapacity`, `push`, `copySlice`) | Agy ByteArray worker | `phase2/bytearray-write-entries` (from `8f49cdfca`) | General `All.entry` entries for `ByteArray.{emptyWithCapacity, push, copySlice}` (unblocking `lean-zip:deflateStored` without specialized proofs; ownership-free result/memory proofs) |
| Statement falsification & validation sweeps | Agy falsification workers (`ef5b08af` F/B, `20cd0be4` A/D; taking over while `fir/neon_agy` is idle) | `val/falsify-fb`, `val/falsify-ad` (from `173cd3638`); `val/check-2672ef196` (`.worktrees/agy-val`) | Adversarial falsification suite for `173cd3638` (`.worktrees/ownership-open/.deps/tmp/falsify-plan.md`); `tableContract?` sweeps (`79e10669c` baseline); differential refcount harness preserved on `.worktrees/differential-test` (`test/differential-refcount`) |
| Lean module system pilot | Claude (`fir/modules_claude`) | `phase2/module-pilot` (`.worktrees/module-pilot`) | 12-file bottom-up `Fir/` Lean module pilot + `Fir/LeanIR/CoreBodies.lean` (evaluating compile-time/artifact numbers before any wider port) |
| General Stage-4 link coverage (`Covers`) | Agy coverage worker | `phase2/link-coverage-general` | `Fir/Compiler/LinkCoverage/{Validation,Planning,Helpers,Batch1,Batch2,General}.lean` (general core `Covers` + Stage-4 Gap 5 witness) |
| x86-64 backend study | `fir/x64_coord_agy`, `fir/x64_codex`, `fir/x64_advisor_claude` | `study/x64-*` (`.worktrees/x64-*`) | Isolated in `integration/x64-study/` (no root or Wasm build changes) |

## Active holds & frozen boundaries

- **Strict hold on core contract & `Spec` landings:** Do NOT land changes to `Fir/Compiler/Contract.lean`, `ResultRel`, `LegalInput`, `Ownership`/`Owned`, `Accepted`, or `Fir/LeanIR/Spec/{Step,Model,HeapWF}.lean` onto `main` while `phase2/compiler-statement` (`173cd3638`) prerequisites (Changes 1–3), falsification checks, and the ownership-free `Array.push` pilot proceed on branches.

## Archive tags (pre-Phase 0 safety snapshots)

- `archive/pre-phase0-main` (`dcd05d809`), `archive/named21-runtime` (`35a53c0e`),
  `archive/validation-neon` (`abee37400`), `archive/wasm-panic` (`860247964`),
  `archive/vbp-vir-lab` (`540539bb5`), `archive/fir-ii-simplify-{objects,entry,flow}`,
  `archive/swarm-entry`, and `archive/ext-*` (8 external worktree snapshots).
