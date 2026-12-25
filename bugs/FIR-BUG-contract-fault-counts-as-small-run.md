---
id: FIR-BUG-contract-fault-counts-as-small-run
status: fixed
classification: fir-semantics
lean-toolchain: leanprover/lean4:v4.37.1
lean-revision: 78f3e2cfc3289d521a7a045739d9f4d0eea95dca
phase: wasm
pass: none
discovered-by: refinement-proof
first-seen: 2026-12-25
reproduction: bugs/repro/FaultThenExhaust.lean
regression: bugs/repro/FaultThenExhaust.lean
---

# Summary

The contract promises that a small run never uses up the memory. A source run
that goes wrong counts as small, because it stops there with a small heap. The
compiled code does not have to stop at that point, and may allocate forever.
So `Contract.Correct` is false for an accepted program.

## Minimal reproduction

`grow y` puts `y` in a new pair and calls itself with the pair. Its parameter has
type `object`. `entry x` has a parameter of type `tobject` and calls `grow x`.
The Tier 1 checker accepts `entry`. The input is the small number 0.

## Exact commands

From `.deps/talos-434/project`, after `make talos-setup`:

```sh
lake env lean ../../../bugs/repro/FaultThenExhaust.lean
```

## Expected semantics

A program that goes wrong may do anything afterwards. This is the meaning of
`goesWrong` in `Behavior.Refines`. The promise about memory should not cover it.

## Actual behavior

The source goes wrong at step 4 with an empty heap: a small number is not an
`object`. The compiled code makes the call and allocates until the memory is
used up. `NoExhaustionWithinHeadroom` forbids this for every small run.

## Proof or differential evidence

The reproduction runs the source, the ownership checker and the compiled bytes.
In Node the module was still running when the time limit ended it. With 1600
bytes left, the interpreter reports exhausted memory. The general theorem needed
the same fact as an extra premise, `noExhaustOnSourceFault`.

## Semantic impact

`Correct` is false for this program, although the compiler does nothing wrong.
Behavior before the fault is not affected.

## Classification and triage

A defect of FIR's statement. `SmallRun` bounds the states that the source
reaches, and says nothing about how the run ends. The compiler needs no change.

## Workaround

The general theorem carries the extra premise `noExhaustOnSourceFault`.

## Upstream tracking

None. Lean is not involved.

## Resolution and regression

Fixed in the contract, with the maintainer's approval (2026-12-25):
`SmallRun` also asks that the run never goes wrong. Programs that pass the strict
checker never go wrong, so the promise keeps its strength for them.
