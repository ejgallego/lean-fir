---
id: FIR-BUG-wasm-none-fvar-erased-guarded-join-admission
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

`Fir.Wasm.supportedJumpArgs` admits a local-variable argument `.fvar e` of ABI
kind `.erased` at a guarded `.object` reset-join parameter, whereas
`Fir.Wasm.compileJump` only special-cases the literal argument `.erased` and
rejects `.fvar e` with `CompileError.malformed`.

## Minimal reproduction

In `Fir/Compiler/GeneralCoverageExamples.lean` (`fvarErasedJumpProgram` /
`fvarErasedGuardedJump_rejected_by_wasmSupported`):

- `entry (x : uint32) : uint32 := return x`
- `deadJoin (obj : object) : uint32 :=`
  declares a join point `j (pObj : tobject) (pFlag : uint8) : uint32` whose
  `pObj` parameter satisfies `guardedObjectJoinParam` (so `joinParamAbiKind?`
  refines `pObj` to `.object`), checks `flag := isShared obj`, and in the
  `Bool.true` (`cidx = 1`) arm binds `let e : erased := .erased` and executes
  `jmp j #[.fvar e, .fvar flag]`.

`fvarErasedJumpModule` satisfies both `Accepted fvarErasedJumpModule `entry`
and `SupportedEntries fvarErasedJumpProgram #[`entry]`, yet `Fir.Wasm.lower
fvarErasedJumpProgram` fails with
`CompileError.malformed "jump argument is not Lean-compatible with its join parameter ABI"`.

## Exact commands

```text
LAKE_CACHE_DIR="$(bash scripts/fir-lake-cache-path.sh)" LAKE_ARTIFACT_CACHE=true LAKE_RESTORE_ARTIFACTS=true lake build Fir.Compiler.GeneralCoverageExamples
```

The theorem `Fir.Compiler.GeneralCoverage.fvarErasedGuardedJump_rejected_by_wasmSupported`
proves, with only standard axioms, that this accepted program still fails to lower
and that `WasmSupported` now rejects it.

## Expected semantics

Every program satisfying `Accepted mod entry` and
`SupportedEntries mod.program #[entry]` should lower cleanly through
`Fir.Wasm.lower`: either `supportedJumpArgs` should require the syntactic
`.erased` argument form (matching `compileJump`), or `compileJump` should handle
an `.fvar` argument whose ABI kind is `.erased` at a guarded `.object` join
parameter by emitting `.i32Const .object 0`.

## Actual behavior

`supportedJumpArgs` evaluates `actual == .erased && expected == .object &&
guardedErasedJoinArgumentSafe ...` using `supportedArgKind? scopedLocals arg`,
which returns `some .erased` for both `.erased` and `.fvar e` (when `e : erased`).
`compileJump` matches `| .erased, .object => pure ([.i32Const .object 0], .object)`
and sends `.fvar e` to `| arg@(.fvar fvarId), .object => ...`, where `actual = .erased`
fails both `actual == .tobject` and `actual.leanCompatible .object`.

## Proof or differential evidence

Proved in `Fir/Compiler/GeneralCoverageExamples.lean`:
`fvarErasedGuardedJump_rejected_by_wasmSupported` establishes:
`Accepted m `entry ∧ ¬ WasmSupported m.program ∧ ¬ SupportedEntries m.program #[`entry] ∧ Fir.Wasm.lower m.program = .error (.malformed "jump argument is not Lean-compatible with its join parameter ABI")`.
Before the fix, `SupportedEntries` accepted the program.

## Semantic impact

Blocks an unconditional `Accepted ∧ SupportedEntries → ∃ m, Fir.Wasm.lower = .ok m`
coverage theorem (`Covers` in `CompilerV2Goal`) until `supportedJumpArgs` and
`compileJump` agree on `.fvar`-bound `.erased` arguments at guarded reset joins.

## Classification and triage

Confirmed compiler admission vs. lowering mismatch between
`Fir/Wasm/WellFormed.lean` (`supportedJumpArgs`) and `Fir/Wasm/Lower.lean`
(`compileJump`).

## Workaround

`Fir/Compiler/GeneralCoverage.lean` isolates the exact side condition
`DirectErasedJumpsProgram` on its general lowering and validation coverage
theorems so the gap remains explicit until resolved.

## Upstream tracking

none

## Resolution and regression

Fixed in `Fir/Wasm/WellFormed.lean` (`supportedJumpArgs`) by requiring the
syntactic `.erased` argument form at guarded `.object` reset-join parameters
(matching `compileJump`). `Fir/Compiler/GeneralCoverage.lean` now proves
`directErasedJumpsProgram_of_wasmSupported`, drops `DirectErasedJumpsProgram`
from all public `GeneralCoverage`, `RoutedCoverage`, and `EncodeCoverage`
theorems, and retains `fvarErasedGuardedJump_rejected_by_wasmSupported` as a
formal regression.
