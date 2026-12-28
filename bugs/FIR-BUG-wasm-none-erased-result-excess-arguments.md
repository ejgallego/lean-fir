---
id: FIR-BUG-wasm-none-erased-result-excess-arguments
status: fixed
classification: wasm-adapter
lean-toolchain: leanprover/lean4:v4.37.1
lean-revision: 6be762c4573d467cf3159beda61a8e74cc269a36
phase: impure
pass: none
discovered-by: refinement-proof
first-seen: 2026-12-28
reproduction: bugs/repro/ErasedResultExcess.lean
regression: bugs/repro/ErasedResultExcess.lean
---

# Summary

A closure gets more arguments than its function takes, and the function returns
an erased value. The source calls the function first and fails afterwards, when it
applies the erased result. The binary had no row for this case and trapped before the
call. If the function never returns, the source runs forever, but the binary trapped.

## Minimal reproduction

`spin y z` has an erased result and calls itself. `entry` builds `pap spin p` and
applies it to two arguments.

## Exact commands

With the build's `LEAN_PATH`:

```sh
lean bugs/repro/ErasedResultExcess.lean
```

## Expected semantics

The source calls `spin` with `p` and `q`, saves `s` in an `.apply` frame and
diverges.

## Actual behavior

Before the repair the emitted binary stopped in node with `RuntimeError: unreachable`.
If the result of `spin` has type object, or if `entry` passes one argument only,
the binary runs forever, as the source does.

## Proof or differential evidence

`applyCandidateAt` in `Fir/Wasm/Lower.lean` returned no row if the result is erased
and arguments are left over. The site has no row either, because the closure takes
too few arguments. It calls `apply_2`, which ended in `unreachable` for this closure.

`checkTier1Wide` and `Unrefined.unrefined` accept the program.
`checkTier1Ownership` rejects it with `closure`, as it does every program with
closures.

## Semantic impact

When this was found the contract used `checkTier1Ownership` and was not affected.
`Accepted` now uses the wide check, which admits this program. Without the repair the
theorem would be false for it. The step of the simulation for too
many arguments needs a row for every closure that the source calls.
If the function returns, the source goes wrong, and the trap is harmless.

## Classification and triage

`wasm-adapter`: the lowering left the row out. No program made by Lean is known
to do this.

## Workaround

None.

## Upstream tracking

None; the defect is in FIR.

## Resolution and regression

The row now does what the other rows do. It calls the function, stores the object word 0
as the result, and applies this word to the arguments that are left. No row matches the
word 0, so the binary traps there, where the source goes wrong. The binaries of the final
captures of 105 library functions keep their size.

Known difference from Lean, outside the contract: Lean's `lean_apply_n` returns a function
value that is not a pointer unchanged, after it has released the arguments. There the
source semantics of FIR goes wrong and the binary traps.
