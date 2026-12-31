---
id: FIR-BUG-wasm-none-erased-cached-call-admission
status: fixed
classification: compiler
lean-toolchain: leanprover/lean4:v4.37.1
lean-revision: 9ac8611abb18eabc38870c0a764c97a770aad374
phase: wasm
pass: none
discovered-by: proof
first-seen: 2026-12-26
reproduction: Fir/Compiler/GeneralCoverageExamples.lean
regression: Fir/Compiler/GeneralCoverageExamples.lean
---

# Summary

`Fir.Wasm.supportedNamedCall` admits a zero-argument `.fap` to a declaration
whose `effectiveDeclarationResultKind?` is `some .erased`, even though
`Fir.Wasm.lower` emits `.call (.runtime (.cacheSet f .erased))` and then
rejects it via `RuntimeOp.abiWellFormed` (`value != .erased`).

## Minimal reproduction

In `Fir/Compiler/GeneralCoverageExamples.lean` (`erasedCachedProgram` /
`erasedCachedCall_rejected_by_wasmSupported`):

- `entry (x : uint32) : uint32 := return x`
- `erasedConst : erased := let e : erased := .erased; return e`
- `deadCaller : erased := let r : erased := .fap erasedConst #[]; return r`

`erasedCachedModule` satisfies both `Accepted erasedCachedModule `entry`
(because `Spec.RC.certify` checks only declarations reachable from `entry`) and
`SupportedEntries erasedCachedProgram #[`entry]`, yet `Fir.Wasm.lower
erasedCachedProgram` fails with
`CompileError.malformed "generated runtime operation violates the semantic ABI"`.

## Exact commands

```text
LAKE_CACHE_DIR="$(bash scripts/fir-lake-cache-path.sh)" LAKE_ARTIFACT_CACHE=true LAKE_RESTORE_ARTIFACTS=true lake build Fir.Compiler.GeneralCoverageExamples
```

The theorem `Fir.Compiler.GeneralCoverage.erasedCachedCall_rejected_by_wasmSupported`
proves, with only standard axioms, that this accepted program still fails to lower
and that `WasmSupported` now rejects it.

## Expected semantics

Every program satisfying `Accepted mod entry` and
`SupportedEntries mod.program #[entry]` should lower cleanly through
`Fir.Wasm.lower`, either by rejecting nullary `.fap` calls to `.erased`-result
declarations in `supportedNamedCall` (or skipping lazy-cache emission for
`.erased` constants, which are always the unit sentinel `0`).

## Actual behavior

`supportedNamedCall` accepts `effectiveDeclarationResultKind? target = some .erased`
for `args.isEmpty = true`. `compileLetValue` emits
`RuntimeOp.cacheSet target.name .erased`, which fails
`RuntimeOp.abiWellFormed` (`| .cacheSet _ value => value != .erased`) during the
whole-module check in `lowerWithClosureTargetFilter`.

## Proof or differential evidence

Proved in `Fir/Compiler/GeneralCoverageExamples.lean`:
`erasedCachedCall_rejected_by_wasmSupported` establishes:
`Accepted m `entry ∧ ¬ WasmSupported m.program ∧ ¬ SupportedEntries m.program #[`entry] ∧ Fir.Wasm.lower m.program = .error (.malformed "generated runtime operation violates the semantic ABI")`.
Before the fix, `SupportedEntries` accepted the program.

## Semantic impact

Blocks an unconditional `Accepted ∧ SupportedEntries → ∃ m, Fir.Wasm.lower = .ok m`
coverage theorem (`Covers` in `CompilerV2Goal`) until `supportedNamedCall` and
`compileLetValue` / `RuntimeOp.abiWellFormed` agree on nullary `.erased`-result
calls.

## Classification and triage

Confirmed compiler admission vs. lowering mismatch between
`Fir/Wasm/WellFormed.lean` (`supportedNamedCall`) and
`Fir/Wasm/Lower.lean` / `Fir/Wasm/ABI.lean` (`compileLetValue` /
`RuntimeOp.abiWellFormed`).

## Workaround

`Fir/Compiler/GeneralCoverage.lean` isolates the exact side condition
`NoErasedCachedCalls` on its general lowering and validation coverage theorems
so the gap remains explicit until resolved.

## Upstream tracking

none

## Resolution and regression

Fixed in `Fir/Wasm/WellFormed.lean` (`supportedNamedCall`) by requiring
`(!args.isEmpty || result != .erased)` so nullary `.fap` calls to `.erased`-result
declarations are rejected at admission (matching `RuntimeOp.abiWellFormed` for
`.cacheSet`). `Fir/Compiler/GeneralCoverage.lean` now proves
`noErasedCachedCalls_of_wasmSupported`, drops `NoErasedCachedCalls` from all
public `GeneralCoverage`, `RoutedCoverage`, and `EncodeCoverage` theorems, and
retains `erasedCachedCall_rejected_by_wasmSupported` as a formal regression.
