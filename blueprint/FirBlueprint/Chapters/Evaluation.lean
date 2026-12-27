import Verso
import VersoManual
import VersoBlueprint
import FirBlueprint.Chapters.ProofScope

open Verso.Genre Verso.Genre.Manual Informal

#doc (Manual) "VBP evaluation cases and parallel swarm checks" =>
%%%
tag := "evaluation-findings"
%%%

This chapter defines acceptance checks and records measured empirical
observations from evaluating Verso Blueprint (`vbp`, bumped from `4177c199c670`
to `0721e601b2d6`, with `verso-cast` `c71d3c6c` and `lean_vir` `f40862f2`)
on FIR v2's 169-node `autoDeps := true` compiler graph under Lean `v4.37.1`
(synced at commit `68976fe37`).

# Measured evaluation metrics (Lean `v4.37.1`, commit `68976fe37`)

:::table +header
*
  * Metric
  * Measured value at `68976fe37`
  * Source / check
*
  * Blueprint chapters / groups / nodes
  * 11 chapters (including {ref "high-level-overview"}[High-Level Overview of FIR]), 7 groups, 169 nodes (158 satisfied, 9 open/partial frontier nodes, 2 isolated `BP-FIR-02` draft holes; 0 unassessed)
  * `blueprint-manifest.json` (`completion.nodes`)
*
  * Blueprint checks / `autoDeps` graph
  * 659/682 checks satisfied; 707 authored Lean refs (0 missing under `strictResolve := true`); 4,754 uses, 308 relations, 2,676 requirements, 0 `sourceDiagnostics`, 0 requirement cycles
  * `blueprint-manifest.json` + Lean ref audit
*
  * Open realizations
  * 3 total — strictly the intentional `BP-FIR-02` `Admission.lean` draft holes (`legacy-admission-external-spec`, `legacy-admission-of-validation`)
  * `frontier.openRealizations`
*
  * Rendered HTML site & link integrity
  * 652 files, 252 HTML files (192 source snapshots), 173,066 verified local targets, 61 native xrefs, 0 errors; total 129.0 MB (123.0 MiB); largest file `blueprint-manifest.json` (37.4 MB / 35.7 MiB); largest HTML page Track C (14.7 MB / 14.1 MiB)
  * `check-site.py _out/site/html-multi --base-path /lean-fir/`
*
  * Build & audit timings
  * Warm `make blueprint` (`talos-setup` + `vbp discover` + `lake build FirBlueprint` + `vbp build` + queue + link check): 2m 38s (158 s); `make blueprint-targets` (unit tests + standard-axiom audit + `Tests/V2Contract.lean`): 15 s
  * Timed `make blueprint` and `make blueprint-targets`
*
  * Swarm queue & Python unit tests
  * `proof_swarm.py queue --all`: 2 `retain-control` controls (`bits32-vertical-slice`, `control-reuse-preserved-scalar`); `test-site.py` (6/6), `test-source-links.py` (11/11), `test_proof_swarm.py` (2/2), `test_audit_blueprint_axioms.py` (2/2)
  * `proof_swarm.py`, `blueprint/test-*.py`, `scripts/test_*.py`
:::

# Observed `vbp` friction and actionable recommendations

Running `vbp discover`, `vbp build`, and `vbp query` across a large real-world
compiler proof (`Fir/` + `FirTalos/` + `mathlib`) surfaced five concrete,
actionable findings for the `verso-blueprint` team:

1. *Missing `(lean := "...")` declarations pass chapter elaboration by default:*
   When upstream proof refactoring renamed `chargedBudget.roomy` to
   `chargedBudgetIn.roomy` (and moved `MarkerShips` between namespaces),
   `lake build FirBlueprint` exited 0 with zero diagnostics under VBP's default
   configuration (`verso.blueprint.externalCode.strictResolve := false`), so
   broken references were caught only minutes later inside FIR's custom
   `FirBlueprint.SourceLinks.capture` hook during `vbp build`. VBP already
   implements `verso.blueprint.externalCode.strictResolve`; FIR now enables
   `weak.verso.blueprint.externalCode.strictResolve := true` in
   `blueprint/lakefile.lean` so missing refs fail fast at chapter elaboration
   time. *Recommendation:* flip the default of
   `verso.blueprint.externalCode.strictResolve` to `true` in `verso-blueprint`.
2. *Silent `requirement-cycle` blast radius from coarse multi-decl nodes:*
   Placing `Contract.Interprets` in `v2-compiler-goals` while `Contract.Hosts`
   (which uses `Interprets`) lived in `v2-target-model` (used by `MeetsContract`
   in `v2-compiler-goals`) created a 2-node coarse-grained grouping cycle even
   though the underlying Lean declarations are strictly acyclic. `vbp build`
   exited 0 with zero CLI diagnostics while silently marking 49 downstream
   proved nodes as `waiting` and repeating `'requirement-cycle'` 26+ times
   inside a single `openRealizations[*].codes` array. *Recommendation:* emit a
   prominent CLI warning (or opt-in failure) naming the exact minimal SCC and
   conflicting declaration pairs, and deduplicate `openRealizations[*].codes`.
3. *Shared Lake artifact caching & source path resolution (resolved in VBP + FIR `Makefile` cleanup):*
   VBP already relativizes source paths (`mkProvenance`) and resolves live
   sources via `LEAN_SRC_PATH` at `vbp build` time (`resolveExternalRefSource?`).
   FIR's earlier `Makefile` workaround (from `f91b8d175`, deleting
   `Chapters/*.olean` and re-elaborating with `LAKE_ARTIFACT_CACHE=false`) was
   therefore stale and has been removed: deleting local `Chapters/*.olean` and
   restoring them from the shared Lake artifact cache now passes `make blueprint`,
   `source-links.py` (337 generated source snapshot files), and `check-site.py`
   with 0 errors, eliminating the ~125 s duplicate chapter re-elaboration step.
4. *`experimental.module := true` mixed-package warning storm & `vbp build` memory/latency:*
   Enabling `experimental.module := true` (required by `FirBlueprint`) while
   importing non-module `FirTalos` (which imports module-system `mathlib`)
   emitted >760,000 repeated `consider adding module` warning lines during
   incremental chapter builds on `4177c199c`, and `prepare lean FirBlueprintMain.lean`
   (`blueprint_render_model%`) took ~6 min for 152 nodes / 615 declarations.
   On `0721e601b`, `#710` eliminated all missing-docstring warnings, `#711`/`#712`
   cut warm `vbp build` to 153 s (2.4× faster), and `vbp build` emitted 0
   module-system warnings. `FirBlueprintMain.lean:12:47` still warns about
   implicit Verso-to-Lean policy selection (`verso.blueprint.policies`).
   *Recommendation:* continue profiling `blueprint_render_model%` scaling on
   large transitive environments and document explicit `verso.blueprint.policies`
   configuration.
5. *Rendered manifest & single-page HTML size scaling:*
   `blueprint-manifest.json` alone reaches 26.5 MiB (28% of the 94.5 MiB site)
   and the Track C section page reaches 14.0 MiB due to inlined preview HTML
   and per-node requirement payloads across 772 previews. *Recommendation:*
   consider splitting per-node preview/requirement data or deduplicating
   repeated subject metadata in `blueprint-manifest.json` so large compiler
   blueprints stay fast to load in browsers and GitHub Pages.

# Pin bump delta: `4177c199c` (`#696`) → `0721e601b` (`#723`)

Bumping `VersoBlueprint` 26 commits forward (updating `verso-cast` to
`c71d3c6c` and `lean_vir` to `f40862f2` with zero `FirBlueprint` API changes)
and removing FIR's stale `Makefile` `.olean`-deletion workaround produced
measurable improvements on the exact same 152-node `9ac8611ab` graph:

:::table +header
*
  * Metric / Finding
  * `4177c199c` (`#696`)
  * `0721e601b` (`#723`)
  * Delta / status
*
  * Warm `vbp build` (`FirBlueprintMain.lean`)
  * 367 s (6m 07s)
  * 153 s (2m 33s)
  * *2.4× faster* (-58%; `#711` + `#712` typed `RenderModel`)
*
  * Warm `make blueprint` (uncontended)
  * 489 s (8m 09s)
  * 278 s before `Makefile` cleanup; stale ~125 s `blueprint-source-chapters` re-elab now removed
  * Shared Lake cache restores `Chapters/*.olean` cleanly (337 source snapshot files, 0 errors; under heavy host contention with `nice -n 19`, end-to-end wall time was 831–900 s)
*
  * `UnifiedFrontier.lean` chapter rebuild
  * ~2 min+ (heavy warning spam)
  * 25 s
  * Fast & clean (`0` missing-docstring, `0` module warnings)
*
  * `make blueprint-targets`
  * 20 s
  * 13–15 s
  * PASS (axiom audit + unit tests + `V2Contract.lean`)
*
  * Missing-docstring warnings (`#710`)
  * Dozens across `UnifiedFrontier` / `ProofScope`
  * 0
  * *Fixed* by `#710`
*
  * Site & manifest sizes (`check-site.py`)
  * 585 files / 218 HTML / 94.2 MiB; manifest 26.5 MiB (27,737,931 B); Track C HTML 14.0 MiB
  * 587 files / 220 HTML / 94.5 MiB; manifest 26.5 MiB (27,737,937 B); Track C HTML 14.0 MiB; 0 errors
  * +2 HTML / +4 targets / +0.35 MB (VIR 26 + `#713` card links); manifest unchanged (+6 B)
*
  * Findings #1–#5 status
  * #1–#5 all open
  * #1 enabled in FIR (`strictResolve := true`, recommend flipping VBP default); #3 resolved (VBP already relativizes paths; FIR `Makefile` cleaned up); #4 largely improved (`#710`/`#711`/`#712`); #2 and #5 remain open
  * Implicit `verso.blueprint.policies` warning still emitted once; minor new upstream docstring linter replay from `VersoBlueprint/SourcePayload.lean`
:::

# BP-FIR-01. Clean build and source snapshots

Run `make blueprint` and `make blueprint-targets` from the FIR root. Confirm
that `vbp discover`, `vbp build`, `proof_swarm.py queue --all`, `check-site.py`,
and `audit_blueprint_axioms.py --build` all pass, and that declaration source
links resolve across `Fir/`, `integration/talos/FirTalos/`, and
`blueprint/FirBlueprint/Targets/`.

# BP-FIR-02. Draft holes vs. proved theorems

Inspect {bpref "legacy-admission-external-spec"}[] and
{bpref "legacy-admission-of-validation"}[] alongside
{bpref "behavior-refines-trans"}[] and {bpref "probe-no-dropped-before-wrong"}[].
Confirm VBP clearly separates open draft holes (`sorry` in `Admission.lean`)
from kernel-checked theorems with zero custom axioms.

# BP-FIR-03. Bottom-up cross-chapter `autoDeps := true` inference

Every formal chapter (`ArchAndSemantics` → `ExecutionAndContract` →
`WasmAndBinary` → `Counterexamples` → `UnifiedFrontier` → `ProofScope`) enables
`set_option verso.blueprint.autoDeps true` with zero `autoDeps := false`
overrides. Verify via `lake exe vbp query uses behavior-refines-trans`,
`lake exe vbp query uses probe-no-dropped-before-wrong`, and
`lake exe vbp query uses v2-binary-core-placed` that VBP infers cross-chapter
Lean dependencies accurately on both statement and proof axes with zero cycles.

# BP-FIR-04. Parallel Codex brief generation on `compiler-v2-refinement`

Run:

```
python3 scripts/proof_swarm.py queue --all
python3 scripts/proof_swarm.py brief bits32-vertical-slice \
  --case 'End-to-end 5-behavior vertical slice' \
  --domain 'Compiled bits32 entry with return, silent loop, I/O, refusal, and heap limit' \
  --consumer 'ArtifactRefines and NoExhaustionWithinHeadroom' \
  --evidence 'kernel-checked proof + lcnf-c-wasm differential match'
```

Verify that `proof_swarm.py` reads the generated manifest cleanly, lists the
`program-instance` controls ({bpref "bits32-vertical-slice"}[],
{bpref "control-reuse-preserved-scalar"}[]), and validates direct proof
branches of {bpref "compiler-v2-refinement"}[].
