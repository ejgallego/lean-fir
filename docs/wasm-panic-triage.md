# Triage Report: `archive/wasm-panic` (`860247964`)

- **Tag / Head:** `archive/wasm-panic` (`860247964f91667bd4804631c062da4aa800b849`, 15 commits)
- **Target:** `phase0/cleanup-and-salvage` (`4e368ff48`, merge-base `11229d5db`)
- **Diff size:** 23 files changed, +2,819 / −150 lines
- **Recommendation:** **Rebase and land onto `main` immediately after `phase0/cleanup-and-salvage` merges** (with the two minor hygiene adjustments below). Do not defer until Phase 1 LCNF semantics lock-down.

## 1. Conflict & Trust Check

- **Merge conflicts:** **Zero.** None of the 23 files changed on `phase0/cleanup-and-salvage` since merge-base `11229d5db`.
- **Trust / Axiom hygiene:** **Clean.** 0 textual `axiom`s, 0 proof placeholders, 0 `unsafe` across all 23 files (passes Phase 0's zero-axiom gate in `scripts/validate_trusted_assumptions.py`).
  - One `@[extern "fir_panic_host_step"] opaque hostStep` lives in standalone test fixture `Fir/Wasm/Emit/SourcePanicFixture.lean:113` (not imported by `Fir.lean` or any proof; optionally move under `integration/talos/artifact/`).
  - One `private partial def comparesBounds` lives in generator script `integration/talos/artifact/FirWasmPanicSource.lean:36` (outside `Fir/` and all proofs; trivially structural).
- **W6 proof & shared-contract impact:** **None.** Zero edits to `Fir/LeanIR/*`, `Fir/Wasm/Concrete/*`, `integration/talos/FirTalos/*`, or `ResidentLinker.lean`. `ResidentArray.trustedSetBangFunction` (consumed by `FirTalos/ConcreteResidentArray.lean`) keeps its exact instruction body; the reporting variant is strictly additive.

## 2. Features & Bugfixes Delivered

1. **Dynamic-index fixes for `Array.get!` and checked `Array.set!`** (`34043d42f`, `db430c935`): wide indices (`≥ 2^32`), multi-limb heap `Nat`s, and shared heap `Nat`s now return the default / original array (matching upstream `lean_array_get` / `lean_array_set`) instead of trapping (`FIR-BUG-wasm-none-array-get-bang-wide-index`, `FIR-BUG-wasm-none-array-set-bang-heap-index`).
2. **`panicCore` parameter-order fix** (`ee77c6da6`): aligns `ResidentFallback.panicFunction` with final LCNF `panicCore ◾ default msg`.
3. **Optional zero-import panic-report range (`fir.panic-report/v1`)** (`eabfb7246`, `c845ffda0`, `12fa1ee68`, `f555fbe64`, `09bfd50ec`, `8adf0a3e1`): `ResidentPanicReport.link` wraps `ResidentLinker.linkModule` without changing default linking, reserving an aligned `(used, overflow)` UTF-8 message ring, replacing `panicCore` and out-of-bounds `Array.get!`/`Array.set!` with report-and-continue, plus JS reader (`panic-report-reader.mjs`) and native C/Lean vs Wasm differential tests.
4. **Browser gate** (`860247964`): adds `browser-panic-check.sh`, `browser-panic.html`, `browser-assert.mjs`, wired into `integration/talos/artifact/check.sh` under `FIR_BROWSER`.

## 3. Rebase Checklist (For Agy / Integrator)

1. Rebase `archive/wasm-panic` onto `main` once `phase0/cleanup-and-salvage` lands.
2. **Drop or reconcile the 3 stale `coordination/lanes/wasm-gen.md` snapshot commits** (`5afc1426c`, `bfbf9d429`, `7650d33a7`), which predate Phase 0's single-worktree layout.
3. **Update `integration/talos/artifact/check.sh`** to resolve `wasm-opt` via the pinned Binaryen resolver (`scripts/fir-binaryen-dir.sh` / `FIR_LCNF_C_WASM_DEPS` from Phase 0 commits `fa28dc9b1`, `f089d2432`) rather than hardcoding `$root/.deps/lcnf-c-wasm/emsdk/upstream/bin/wasm-opt`.
4. Verify with `make check`, `make talos-check`, and `bash integration/talos/artifact/check.sh`.
