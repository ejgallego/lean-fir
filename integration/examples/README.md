# FIR Real-World Examples & Unified Multi-Module Capture Harness

This directory provides a duplicate-free, declarative harness for compiling and
verifying real-world Lean 4 programs through FIR into Wasm32:

- **`ModuleLink.lean`** (`lake build moduleLink`): parallel, mtime-cached
  multi-module final-LCNF capture and resident-linker CLI.
  - Supports both Lean 4.37 `module` files (via `Fir.Wasm.Emit.ModuleSource.compile`)
    and ordinary non-`module` Lean files (via `Elab.processHeaderCore` with
    `isModule := false`).
  - Persists per-module `Array (Decl .impure)` captures using Lean's
    `CompactedRegion.save` / `CompactedRegion.read` under worktree-local
    `.deps/examples-build/modcache/` (no source or build duplication).
  - Runs Stage-2 internalization only on residual non-extern `Init`/`Std`/`Lean`
    stdlib definitions.
  - Emits `<out>.wasm`, `<out>.wasm.rt-ops.json`, and `<out>.wasm.manifest.json`.
- **`../wasm-runtime/fir-wasm-runtime.mjs`**: the single shared JS Wasm32
  object/ABI codec and rewind runtime.
  - Enforces **strict zero-import** instantiation by default.
  - Supports explicit opt-in **`diagnostic-frontier`** mode with per-import
    dynamic call-count accounting and `maxFrontierImports` ratchets so frontier
    progress is transparent and regressions fail loudly.
- **`registry.mjs` & `run-examples.mjs`**: declarative registry and single
  parity runner for all in-repo examples (`lean-json`, `fir-selfhost-encode`,
  `fir-selfhost-lower`, `bv-bitblast`) and reusable external verifiers
  (`con-leche`, `lean-zip`).

## Quick Start

```sh
# 1. Unit-test the shared Wasm32 runtime library (< 100ms, no Lean build needed)
node --test integration/wasm-runtime/fir-wasm-runtime.test.mjs

# 2. List registered in-repo examples
node integration/examples/run-examples.mjs --list

# 3. Build and verify one or all in-repo examples (outputs go to .deps/examples-build/)
node integration/examples/run-examples.mjs --only lean-json,fir-selfhost-encode
node integration/examples/run-examples.mjs --json

# 4. Re-verify already-built artifacts without invoking Lake
node integration/examples/run-examples.mjs --no-build
```
