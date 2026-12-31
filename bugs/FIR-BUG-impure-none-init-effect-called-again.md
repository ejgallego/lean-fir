---
id: FIR-BUG-impure-none-init-effect-called-again
status: fixed
classification: fir-semantics
lean-toolchain: leanprover/lean4:v4.37.1
lean-revision: 6be762c4573d467cf3159beda61a8e74cc269a36
phase: impure
pass: none
discovered-by: independent-review
first-seen: 2026-12-31
reproduction: bugs/repro/InitEffectTwice.lean
regression: Fir/LeanIR/Spec/Tests/Machine.lean
---

# Summary

Lean runs an `@[init]` function of type `IO Unit` at startup, and the program can
call it again like any other function. In FIR's machine the second call goes
wrong.

## Minimal reproduction

```lean
initialize counter : IO.Ref Nat ← IO.mkRef 0
@[init] def setup : IO Unit := counter.modify (· + 1)
def main : IO Unit := do
  setup
  IO.println s!"setup ran {← counter.get} times"
```

This is `bugs/repro/InitEffectTwiceNative.lean`. `InitEffectTwice.lean` is a small
LCNF program of the same shape, without the reference.

## Exact commands

```sh
lake env lean bugs/repro/InitEffectTwice.lean
lean -c .deps/twice.c bugs/repro/InitEffectTwiceNative.lean
leanc -o .deps/twice .deps/twice.c && .deps/twice
```

## Expected semantics

The compiled program prints `setup ran 2 times`. `emitDeclInit` adds a call to the
module initializer; the function itself is ordinary.

## Actual behavior

Before the repair, the program that calls `setup` again went wrong. The control,
which does not call it again, terminated. `checkModule` accepts both.

## Proof or differential evidence

Both were run on 2026-12-31 with Lean v4.37.1. `SpecLcnf.moduleOf` gives such a
function the class `initEffect`, and `invoke` accepted that class only while the
machine was loading.

## Semantic impact

Undefined source behavior permits anything, so no theorem was violated, but the
source semantics was too weak for these programs. The two safety checks reject
every program with an initialization order, so no accepted program is affected.

## Classification and triage

A difference in the source semantics.

## Workaround

none

## Upstream tracking

none

## Resolution and regression

Fixed on 2026-12-31 by the commit "Let a program call an `@[init]` function again".
After startup, `invoke` accepts a function of class `initEffect` when it has an
argument, like a regular function. The initializer of a module (`moduleInit`) still
cannot be called. `Spec/Tests/Machine.lean` checks both, and the reproduction now
terminates in both cases.
