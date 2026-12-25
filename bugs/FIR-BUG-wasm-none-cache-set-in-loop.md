---
id: FIR-BUG-wasm-none-cache-set-in-loop
status: fixed
classification: fir-semantics
lean-toolchain: leanprover/lean4:v4.37.1
lean-revision: 78f3e2cfc3289d521a7a045739d9f4d0eea95dca
phase: wasm
pass: none
discovered-by: refinement-proof
first-seen: 2026-12-25
reproduction: bugs/repro/CacheSetInLoop.lean
regression: bugs/repro/CacheSetInLoop.lean
---

# Summary

A function that calls itself in tail position and reads a lazy constant does not
compile to bytes. The source checker accepts it, and it lowers. No wrong code is
produced: the linker stops with an error.

## Minimal reproduction

`big := (3, 3)` is a constant. `loop x := let c := big; loop c` is refused, and
the same function that returns `c` compiles.

## Exact commands

From the repository root, after `lake build Fir`:

```sh
lake env lean bugs/repro/CacheSetInLoop.lean
```

## Expected semantics

`Covers` in `Fir/Compiler/Contract.lean`: the compiler accepts every supported
program.

## Actual behavior

`resident linker left 1 function import(s)`. The import is `cacheSet`.

## Proof or differential evidence

`lowerWithTailCalls` turns the self call into a jump, so the body of the function
is now inside a `loop`. `rewriteInstruction` in `Fir/Wasm/Emit/ResidentCache.lean`
goes into `block` and `ifElse`, and not into `loop`. The call of `cacheSet` inside
the loop stays an import.

With the missing case, the reproduction compiles. This was tried in a copy of the
file, and not in the repository:

```lean
  | .loop label body =>
      .loop label (body.map (rewriteInstruction rewrites))
```

## Semantic impact

None on compiled programs. `Covers` is false for the binary backend.

## Classification and triage

A missing case in the emitter, owned by W7. The functions `rewriteInstruction` in
`ResidentNumeric.lean` and `rewriteRuntimeInstruction` in `ResidentRuntime.lean`
have no `loop` case either. The linker runs them on headers and on helper bodies,
so user code does not reach them. Whether a helper body with a loop does was not
checked.

## Workaround

None.

## Upstream tracking

None.

## Resolution and regression

Fixed. Added the missing `.loop` recursion case to `rewriteInstruction` in `Fir/Wasm/Emit/ResidentCache.lean`, `rewriteInstruction` in `Fir/Wasm/Emit/ResidentNumeric.lean`, and `rewriteRuntimeInstruction` in `Fir/Wasm/Emit/ResidentRuntime.lean`. `bugs/repro/CacheSetInLoop.lean` now verifies `self call true: accepted, lowers, compiles`.
