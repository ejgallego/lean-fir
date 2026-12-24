---
id: FIR-BUG-wasm-none-array-get-bang-borrowed-default-leak
status: fixed
classification: wasm-adapter
lean-toolchain: leanprover/lean4:v4.37.1
lean-revision: 6be762c4573d467cf3159beda61a8e74cc269a36
phase: wasm
pass: none
discovered-by: proof
first-seen: 2026-12-24
reproduction: Fir/Compiler/ArrayDefaultLoan.lean
regression: integration/talos/artifact/resident-array-client.mjs
---

# Summary

Out of bounds, the emitted helper for `Array.get!InternalBorrowed` retained the
default it returned. The result is a loan, so no caller releases that share.
The memory then no longer represents the source heap, and the helper cannot
satisfy `OracleRel`.

## Minimal reproduction

```lean
def viaInst {α} [Inhabited α] (xs : Array α) (i : Nat) (f : α → Nat) : Nat := f xs[i]!
```

Final Impure LCNF of `viaInst._redArg`, whose parameter `inst.1` is borrowed:

```
let _x.2 := Array.get!InternalBorrowed ◾ inst.1 xs i;
inc _x.2;
let _x.3 := f _x.2;
return _x.3
```

The call `f` consumes the share of the explicit `inc`. If the index is out of
bounds, the share taken inside the helper has no owner.

## Exact commands

```sh
lake build Fir.Compiler.ArrayDefaultLoan
```

## Expected semantics

`ExplicitRC.lean` chooses the borrowed variant only if the result is borrowed. It
records both the array and the `Inhabited` argument as parents of the result, so
the default outlives the loan. The helper should return the default and leave its
count alone. The source meaning (`arrayMeaning`) and `resultModeFor` say the same.

## Actual behavior

`getBangOutOfBounds` in `Fir/Wasm/Emit/ResidentArray.lean` calls `fir_inc_once` on the
default in both variants.

## Proof or differential evidence

`retained_loan_unrelated`: if the heaps were related, and the default is a live
object that is neither persistent nor frozen, then after one such retain no
address map that keeps its address relates the memory to the unchanged source
heap. `array_serves` proves that a host without the retain is correct.

## Semantic impact

The result and the report are right, and the extra share cannot cause an early
release. The default is never freed. The refinement of the emitted helper
is false for ordinary defaults, which blocks the link between `tableHost` and the
emitted code for this one operation.

## Classification and triage

Lean's `lean_array_get_borrowed` has the same `lean_inc`, so native Lean leaks this
share too. `FIR-BUG-wasm-none-array-get-bang-default-ownership` added the
retain to both variants to mirror it. That is right for `Array.get!Internal`, whose
result is owned. For the borrowed variant, that card assumed a caller that releases
the result, which `ExplicitRC` does not generate.

## Workaround

None.

## Upstream tracking

none

## Resolution and regression

`getBangOutOfBounds` retains the default only for `Array.get!Internal`, whose result
is owned. `checkGetBangBounds` in `resident-array-client.mjs` checks both variants at
every index: a borrowed default keeps its count, and an owned one gains one share.
Native Lean still leaks the share, so `resident-panic-source-client.mjs` expects one
share less than the native program for the default of the first read in
`hostAlternate`.
