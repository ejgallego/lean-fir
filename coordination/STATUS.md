# FIR live operational roster

- **Integration coordinator:** `fir/coord_agy`.
- **Accepted `main`:** `36c9eea81` (Stack 3: 32B freed-block reuse, 52-file `LinkCoverage` splits, `mayErase` in `Spec/Check.lean`, doc cleanup, JS `BIG_NATURAL_MARKER = 2`; Lean `v4.37.1`, Talos `8c960320a` + AGPL-3.0 Lean-module patch, `VersoBlueprint` `0721e601b`).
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
| Coordination, Blueprint & `main` integration | `fir/coord_agy` | `main` (`/home/egallego/lean/fir`) | `coordination/STATUS.md`, `AGENTS.md`, `README.md`, `blueprint/`, `main` fast-forward integration & combined landing gates |
| Track 1 Delta A+B pilot | `fir/advisor_claude` | `phase2/delta-ab-pilot` (`.worktrees/ownership-open`, `4d7e0c42a`) | `Draft/` Delta A+B simulation (`runFacts_of_binary_AB` closed, `plain_meetsContractAB` proved), real-program sweep, 1-page RFC draft |
| Delta A+B binary reachability & `BinaryTableAB` | `fir/astra_codex` | `phase2/delta-ab-kept-sites` (`.worktrees/codex-delta-ab-checked`, `0ff737fbe`) | Additive `Draft/` binary bridge (`Draft/BinaryTableAB.lean`, `CodeGapsAB.outside`), zero `Contract.lean`/`Spec` edits |
| Stage 4 `Covers` & wide `Nat.{div,mod,pow}` | `fir/headroom_codex` | `phase2/covers-post-stack3` (`d6b57f4b3`, audited `PASS`), `phase2/wide-nat-div-mod-pow-close` (`.worktrees/codex-wide-nat-close`, `827392f05`) | Stage 4 `Covers` Option C proofs (queued for Stack 4 + Emilio RFC); wide `Nat.{div,mod,pow}` production-worker analysis |
| `Joint.All.entry` helper wiring | `fir/coder_a_claude` | `phase2/array-set-inline-entry` (`27badfbf9`, Agy `PASS`), `phase2/joint-string-writes` (`2c37eab98` + draft `PrimitiveTypes.lean` lease) | `Array.{swap,pop,uset,set}` wired; drafting additive `String` meanings + `Joint.All.entry` wiring on draft branch |
| `prettyM:trace` 19/19 & `Int.mul`/`Nat.shiftLeft` / cache-slot repair | Agy subagents (`c273be98`, `ef5b08af`, `20cd0be4`, auditor `ca8a03a3`) | `phase2/pretty-19-of-19` (`87661e0d4`), `phase2/int-mul-shiftleft-on-630bbefe9` (`2999822fc`), `fix/cache-slot-nonvacuous-nullary`, `fix/require-list-cons-and-contains-release` (`67e90cfa6`) | Queued for Stack 4 landing; `ca8a03a3` independent 0-CPU Agy audit lane |
| Lean modules & monolith splits | `fir/modules_claude` | `tooling/check-blueprint-only` (`9ccbea9cd`), `tooling/firtalos-b1-stack3` (`.worktrees/module-batch4`) | `FirTalos/` Lean module port (batch 1 = 48 files) + `check_build_coverage.py` Blueprint-only guard |
| Verso Blueprint auto-open tracking | `fir/vbp_claude` | `tooling/blueprint-auto-open` (`.worktrees/vbp-claude`) | `blueprint/FirBlueprint/Status.lean`, live `goal_of_gaps`/`Check.covers?` scorecard, `make blueprint` profiling |
| `Spec` cleanup & emitter repairs | `fir/claude` | `cleanup/older-semantics` (`.worktrees/docs-talos-readme`, `fdaf3f319`) | Unused `Spec`/legacy cleanup; next: `String.ofList`/`Array.mk` retain-before-release fix (Fable spec) + local-slot measurement |
| Validation & capture fixes | `fir/neon_agy` | `val/fix-capture-transient-ext` (`.worktrees/agy-val`, `1146b3840`) | Transient `EnvExtension` capture fix (`prettyFormatTraceRaw` `AcceptedAB = true`, queued for Stack 4) |
| Compiler design & RFC review | `fir/fable_claude` | Read-only design & RFC review | `Covers` Option C, `Draft/DeltaAB`, `PrimitiveTypes.lean` votes, `Nat.{div,mod,pow}` scratch-bank repair |
| `con-leche` browser demo | `fir/demo_claude` | `demo/con-leche-browser` (`.worktrees/con-leche-demo`) | Full 46,446-record self-check accepted in Node & Chrome |
| x86-64 backend study & resident runtime | `fir/x64_coord_agy`, `fir/x64_codex` (paused clean `fc8161860`), `fir/x64_advisor_claude` | `study/x64-*`, `phase2/wide-nat-workers-descriptors` (`fc8161860`) | Isolated x64 study; `x64_advisor_claude` queued for `con-leche`/`lean-zip` resident primitives + isolated allocator study |

## Active holds & frozen boundaries

- **Commandment 9 (HARD):** No changes to `Fir/Compiler/Contract.lean` (`Covers` Option C RFC, Track 1 Delta A+B RFC) or `Refines` (Fork 1) land on `main` without Emilio's explicit RFC sign-off. All draft work stays on dedicated draft branches.
- **Opus 5.6 audit gate:** Every Opus 5.6 commit requires independent Agy + Codex line-by-line audit before landing on `main`.

## Archive tags (pre-Phase 0 safety snapshots)

- `archive/pre-phase0-main` (`dcd05d809`), `archive/named21-runtime` (`35a53c0e`),
  `archive/validation-neon` (`abee37400`), `archive/wasm-panic` (`860247964`),
  `archive/vbp-vir-lab` (`540539bb5`), `archive/fir-ii-simplify-{objects,entry,flow}`,
  `archive/swarm-entry`, and `archive/ext-*` (8 external worktree snapshots).
