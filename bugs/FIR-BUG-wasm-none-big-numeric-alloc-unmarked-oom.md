---
id: FIR-BUG-wasm-none-big-numeric-alloc-unmarked-oom
status: fixed
classification: compiler
lean-toolchain: leanprover/lean4:v4.37.1
lean-revision: 6be762c4573d467cf3159beda61a8e74cc269a36
phase: wasm
pass: none
discovered-by: invariant-check
first-seen: 2026-12-25
reproduction: bugs/repro/BigNumericAllocUnmarkedOom.lean
regression: bugs/repro/BigNumericAllocUnmarkedOom.lean
---

# Summary

`ResidentBigNumeric.allocateFunction` guards the 32-bit limb-count ceiling
(`countParam < 536870908`) with plain `unreachable` instead of
`ResidentAllocator.oomTrapName`, so multi-limb arithmetic overflow traps without
marking `oomFrontierMark` (`0xFFFFFFFF`) and is misclassified as `.goesWrong`
by `BinaryModel`.

## Minimal reproduction

Inspect `Fir.Wasm.Emit.ResidentBigNumeric.allocateFunction.body` (called by
`ResidentNatMultiplication.function` with `capacity = na + nb` and
`ResidentBigNumeric.callSumCarry` with `resultCountLocal = countLocal + carryLocal`).

## Exact commands

```sh
lake build Fir
lake env lean bugs/repro/BigNumericAllocUnmarkedOom.lean
```

## Expected semantics

Exceeding the 32-bit linear-memory limb-count ceiling (`536870908 = (2^32 - 32) / 8`)
is an out-of-memory condition and should trap via `ResidentAllocator.oomTrapName`
(writing `0xFFFFFFFF` to the heap frontier global) so `BinaryModel.trappedBehavior`
classifies the trap as `.exhausted`.

## Actual behavior

`Fir/Wasm/Emit/ResidentBigNumeric.lean:518-521` uses `trapUnlessTrue` (plain
`.unreachable`), leaving the frontier global at its last aligned address.
`Fir/Wasm/Emit/ResidentBigNumeric.lean:2135` also omits checking for
`ResidentAllocator.oomTrapName`, and
`integration/talos/FirTalos/ConcreteResidentBigNumericAllocator.lean:51-54`
mirrors the unmarked `trapUnlessTrueSource`.

## Proof or differential evidence

`bugs/repro/BigNumericAllocUnmarkedOom.lean` checks that
`ResidentBigNumeric.allocateFunction.body` contains an `.unreachable` guard for
`536870908` and zero calls to `ResidentAllocator.oomTrapName`.

## Semantic impact

Falsifies `Contract.Correct binaryModel prims` (`CompilerV2Goal`) on valid
multi-limb `Nat`/`Int` operations (`Nat.mul`, `Nat.pow`, `Nat.shiftLeft`,
`Int.mul`, `Nat.add` carry) whose result exceeds `536870907` 64-bit limbs.

## Classification and triage

W7 emitter bug in `Fir/Wasm/Emit/ResidentBigNumeric.lean` (plus lockstep proof
update in `integration/talos/FirTalos/ConcreteResidentBigNumericAllocator.lean`).
Routed to W7 (`Astra`) and W6.

## Workaround

none

## Upstream tracking

none

## Resolution and regression

The count guard calls the required allocator OOM helper at the first
unrepresentable count, before scaling. Successful Talos adaptation supplies
the helper index while the call-level success theorem keeps its original
premises. The regression checks the guard and the resident BigNumeric client
checks the frontier mark and recovery at 536870908 limbs.
