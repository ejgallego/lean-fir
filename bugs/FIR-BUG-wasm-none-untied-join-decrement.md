---
id: FIR-BUG-wasm-none-untied-join-decrement
status: fixed
classification: fir-semantics
lean-toolchain: leanprover/lean4:v4.37.1
lean-revision: 78f3e2cfc3289d521a7a045739d9f4d0eea95dca
phase: wasm
pass: none
discovered-by: refinement-proof
first-seen: 2026-12-25
reproduction: bugs/repro/UntiedJoinDecrement.lean
regression: bugs/repro/UntiedJoinDecrement.lean
---

# Summary

An accepted program compiled to code that trapped where the source returns. The
compiler took a small number for a heap object, and released it without a check.

## Minimal reproduction

`f x := jp j p g := (if g is false then dec p; return 7); jump j x false`. On the
number 5 the source returns 7. The compiled module trapped.

## Exact commands

From `.deps/talos-434/project`, after `make talos-check`:

```sh
lake env lean ../../../bugs/repro/UntiedJoinDecrement.lean
```

## Expected semantics

`Correct` in `Fir/Compiler/Contract.lean`: the target returns 7.

## Actual behavior

`trap: unreachable`, in the interpreter and in Node.

## Proof or differential evidence

`guardedObjectJoinParam` in `Fir/Wasm/Lower.lean` gives a `tobject` join parameter
the kind `object` if its uses are all in the false arm of a flag parameter. The idea
is that the flag comes from `isShared`, so the value is a heap object there. Nothing
checks this at a jump. `compileJump` emits a plain `local.get`. `supportedJumpArgs`
in `Fir/Wasm/WellFormed.lean` tests `leanCompatible` first, which holds for every
pair of object kinds, so `guardedObjectJoinArgumentSafe` never decides.
`specializeCheckedDecrements` in `Fir/Wasm/Emit/ResidentRelease.lean` then makes the
checked decrement of an `object` local unchecked.

With a second arm that also uses `p`, the kind stays `tobject` and the program returns 7.

## Semantic impact

Wrong code. `Correct` was false for the binary backend. Tier 1 is not affected, since
the decrement pass runs in the linker. The reset code of Lean ties the flag to the
value, and no Lean source is known that gives an untied jump.

## Classification and triage

Two repairs were considered. The first is applied.

1. Specialize only locals of kind `tagged`. No accepted program can break this, and
   it makes the proof of the pass smaller. The cost is an inline test at a decrement
   of an `object` local. The kind `tagged` is safe: only a declared type or the result
   of a helper gives it, and the source goes wrong when it binds a heap object to a
   variable of that type.
2. Refuse a jump whose flag is not tied to the value, in `compileJump` and in
   `supportedJumpArgs`. The generated code does not change. The proof then needs
   the tie as an invariant of the simulation.

## Workaround

None.

## Upstream tracking

None.

## Resolution and regression

Fixed. `specializeCheckedDecrements` leaves every decrement alone that is not on a
`tagged` local. Both lines of the reproduction return 7.
