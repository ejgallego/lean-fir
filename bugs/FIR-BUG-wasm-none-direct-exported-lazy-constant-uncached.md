---
id: FIR-BUG-wasm-none-direct-exported-lazy-constant-uncached
status: fixed
classification: compiler
lean-toolchain: leanprover/lean4:v4.37.1
lean-revision: 6be762c4573d467cf3159beda61a8e74cc269a36
phase: wasm
pass: none
discovered-by: differential-testing
first-seen: 2026-12-31
reproduction: bugs/repro/DirectExportedLazyConstant.lean
regression: bugs/repro/DirectExportedLazyConstant.lean
---

# Summary

A directly exported 0-parameter `closedLazy` declaration that has no internal
call site in any declaration body receives no cache slot and no persistence
mark (`Fir.Wasm.Lower.cachedDeclarationNames` omits it from
`module.initializers`, so `CachedExport.route` exports the raw uncached body).
Under repeated calls on one persistent Wasm instance, this causes observable
miscompilation against `Spec`: duplicate panic reports on repeated calls and a
Call-2 use-after-free trap when a returned heap constant is consumed owned
more than once.

## Minimal reproduction

See `bugs/repro/DirectExportedLazyConstant.lean` and
`bugs/repro/direct-exported-lazy-constant.mjs`, which compile three valid
`Spec.checkModule`-passing modules via `compileBinaryArtifact` and run them
on one persistent V8 instance:

1. **`direct_panic` (fails):** `c_direct : () -> tobject` calls
   `panicCore "direct-lazy-boom"` and returns `42`, exported directly in
   `#[`c_direct, `toU32]` with no internal caller. Repeated calls
   `[c_direct(), c_direct(), toU32(res 0), toU32(res 1)]` produce 1 report in
   `Spec` vs 2 reports in V8.
2. **`direct_obj_uaf` (fails):** `c_obj : () -> object` constructs a heap
   `Pair(2^64 + 111, 2^64 + 222)`, exported directly in `#[`c_obj, `ownedSum]`
   with no internal caller. Repeated calls
   `[c_obj(), ownedSum(res 0), ownedSum(res 0)]` (where `ownedSum` takes `p`
   owned and decrements it) return `[heap, 333, 333]` in `Spec` vs trapping
   with `RuntimeError: unreachable` on Call 2 in V8.
3. **`slotted_panic_control` (passes):** Identical panicking constant
   `c_slotted` with one internal caller `wrap` gets `slots = ["c_slotted"]`,
   and `[c_slotted(), c_slotted()]` emits 1 report in both `Spec` and V8.

## Exact commands

```sh
export LAKE_CACHE_DIR="$(bash scripts/fir-lake-cache-path.sh)" LAKE_ARTIFACT_CACHE=true LAKE_RESTORE_ARTIFACTS=true
lake env lean --run bugs/repro/DirectExportedLazyConstant.lean .deps/repro/direct-exported-lazy-constant
node bugs/repro/direct-exported-lazy-constant.mjs .deps/repro/direct-exported-lazy-constant
```

## Expected semantics

In `Spec` (`Fir/LeanIR/Spec/Step.lean`), every 0-parameter `closedLazy`
declaration is evaluated at most once per instance: the first call pushes
`Spec.Frame.cache entry`, runs the body, marks the reachable returned heap
graph persistent via `Spec.persistAt` (`persistent = true, rc = 0`), and
stores `(entry, v)` in `rt.globals`. Subsequent calls to `entry` return the
cached value without re-executing side effects (`panicCore`), and owned
decrements on the returned persistent object are no-ops.

Therefore:
- `direct_panic` must terminate with `reports = ["direct-lazy-boom"]` (1 report).
- `direct_obj_uaf` must terminate with `results = [heap, 333, 333]` and `reports = []`.

## Actual behavior

1. `Fir.Wasm.Lower.cachedDeclarationNames` (`Fir/Wasm/Lower.lean:479-483`)
   collects only 0-parameter declarations referenced by `.fap` sites inside
   `.code` bodies (`collectCachedCallsCode`). A directly exported 0-parameter
   `closedLazy` declaration with no internal caller is omitted from
   `module.initializers` (`slots = []`).
2. `Fir.Wasm.Emit.CachedExport.routeOne` (`Fir/Wasm/Emit/CachedExport.lean:190`)
   checks `module.initializers.findIdx? (· == name)`, receives `none`, and
   leaves the export pointing directly at the raw uncached initializer body
   (no cache flag check, no `cacheSet`, and no `fir_mark_persistent`).
3. Running `node bugs/repro/direct-exported-lazy-constant.mjs` on `main @ 0b762406f` produces:
   - `FAIL direct_panic (slots=[]): reports mismatch: binary=["direct-lazy-boom","direct-lazy-boom"] vs source=["direct-lazy-boom"]`
   - `FAIL direct_obj_uaf (slots=[]): binary trapped at call 2 (RuntimeError: unreachable), while Source terminated`
   - `PASS slotted_panic_control (slots=["c_slotted"], reports=["slotted-boom"])`

## Proof or differential evidence

Reproduced directly against `compileBinaryArtifact` on `main @ 0b762406f`
using `bugs/repro/DirectExportedLazyConstant.lean` and V8 (`node`).

**Interaction with the present single-call theorem on `main @ 0b762406f`:**
The current single-call contract on `main` hides both failures behind two
single-call carve-outs rather than fixing the emitter:

1. **`LegalInput.entrySlot` (`Fir/Compiler/Contract.lean:282-284`):**
   `entrySlot : input.rt.globals.lookup entry = none ∨ entry ∈ slots` explicitly
   forbids starting a call to an unslotted constant with `entry` already cached
   in `input.rt.globals`. This prevents the single-call theorem from ever
   stating Call 2 of `direct_panic` (`[c_direct(), c_direct()]`).
2. **`Contract.ResultRel` (`Fir/Compiler/Contract.lean:290-297`) and
   `HostedUnslottedLazy.lean`:**
   Earlier card `bugs/FIR-BUG-wasm-none-unslotted-closed-lazy-persist.md`
   discovered the `rc = 1` vs `rc = 0` discrepancy on Call 0 and closed it at
   the proof layer (`integration/talos/FirTalos/HostedUnslottedLazy.lean`) by
   observing that `ResultRel` only asks for some `Same`-equivalent target
   runtime `rt` (dropping unslotted `entry` from `rt.globals` and replacing the
   persisted `rc = 0` cell in `s.final.heap` with a non-persistent `rc = 1`
   cell). Because `Same` ignores persistence, the single-call theorem accepts a
   non-persistent `rc = 1` return value; however, chaining Call 0 -> Call 1 ->
   Call 2 on one persistent instance (as in `MainStatement.lean`, where `Source`
   retains the persisted `rt'` from Call 0) immediately triggers the Call-2 UAF
   trap in `direct_obj_uaf` and the duplicate report in `direct_panic`.

## Semantic impact

Any closed Wasm binary exporting a 0-parameter `closedLazy` constant without an
internal caller violates Lean's lazy-constant semantics under repeated calls on
a single instance: side-effecting initializers (`panicCore`) re-run on every
call, and heap-allocating constants are returned non-persistent (`rc = 1`) and
freed on the first owned consumption, causing use-after-free traps on
subsequent calls.

## Classification and triage

Confirmed compiler bug (`compiler`) in `Fir/Wasm/Lower.lean`
(`cachedDeclarationNames`). Fix in the emitter by including 0-parameter
`.closedLazy` declarations (or exported 0-parameter declarations) in
`cachedDeclarationNames` (unreachable ones are already pruned by
`ResidentDeadCode.pruneToExports`), rather than carving out unslotted entries
in the top-level theorem statement.

## Workaround

Call the constant through a wrapper function (adding an internal `.fap` site),
as demonstrated by `slotted_panic_control`.

## Upstream tracking

none

## Resolution and regression

Fixed on branch `fix/exported-constant-cache-slot`:

1. `Fir.Wasm.cachedDeclarationNames` (`Fir/Wasm/Lower.lean`) now appends every
   0-parameter `.code` declaration with a non-void, non-erased ABI result kind
   (`isCachedConstantDecl`, covering both `.closedLazy` and `.simpleGround`
   constants), while `CacheArity.regular_not_cached` continues to guarantee that
   regular (parameterized) declarations never receive cache slots.
2. `Fir.Wasm.addDeclaredCacheOps` (`Fir/Wasm/Lower.lean`) emits the matching
   `RuntimeOp.cacheSet` entries in `module.runtimeOperations` so
   `CachedExport.route` routes every directly exported constant without
   shifting runtime import indices, and `ResidentRelease.specializeCheckedDecrements`
   + `ResidentDeadCode.pruneToExports` continue to drop unused slots and ops
   for unexported dead constants.
3. `Fir.Wasm.validateModuleShapeWithIndex` (`Fir/Wasm/Validate.lean`) uses
   `runtimeOperationsValid` to accept declared initializer `.cacheSet` entries,
   and `ResidentPanicReport.installPanic` preserves pre-routed `.cacheSet`
   entries via `collectRuntimeOpsFrom module.runtimeOperations #[panicFunction]`.

Verified against both `bugs/repro/DirectExportedLazyConstant.lean` +
`bugs/repro/direct-exported-lazy-constant.mjs` (3/3 PASS: `direct_panic`,
`direct_obj_uaf`, `slotted_panic_control`) and the `.simpleGround`
`LeakyConstant` reproducer (slots lists `c`, repeated calls return the same
pointer with persistent `rc = 0` header flags `3`).
