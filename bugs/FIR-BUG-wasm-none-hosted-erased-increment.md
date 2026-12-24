---
id: FIR-BUG-wasm-none-hosted-erased-increment
status: fixed
classification: wasm-adapter
lean-toolchain: leanprover/lean4:v4.37.0-rc2
lean-revision: e99b5fdd9a41f5f99b9b4b16d1e6cb7bd530f508
phase: wasm
pass: none
discovered-by: refinement-proof
first-seen: 2026-12-24
reproduction: integration/talos/FirTalos/HostedIncrement.lean
regression: integration/talos/FirTalos/HostedIncrement.lean
---

# Summary

A checked, nonpersistent retain succeeds on a source erased value. Its
related concrete representation is word zero. The hosted increment helper
traps on that word.

## Minimal reproduction

Use a unary `tobject` entry. Increment its argument by one with checking
enabled, decrement it once and return the argument. Supply the erased value
and its related physical zero.

## Exact commands

```sh
make talos-setup
cd .deps/talos-434/project
lake build FirTalos.HostedIncrement
```

## Expected semantics

`Spec.retains` accepts a positive checked retain of an erased argument
without changing the heap. The following balanced release is also a no-op.

## Actual behavior

`incrementStep` calls `incrementReference`. The sentinel branch rejects
zero as `expectedObject` even with checking enabled.

## Proof or differential evidence

`HostedIncrement` checks `supportedProgram` and `checkTier1Ownership`,
proves `Spec.EntryArgs` with no retained host shares, and proves the input
value relation at every address map. The source reaches `.ret .erased` in
five steps with empty heap and trace. Compilation, export lookup and host
resolution succeed. The resulting `Wasm.run` traps with a host failure of
`.runtime (.source (.runtime .expectedObject))` on input `.i32 0`.
This is a differential check of the executable paths. It does not by itself
construct every premise of a `MeetsContract` counterexample.

## Semantic impact

An increment proof for all operands cannot infer that a successful source
step implies a successful host invocation from the value relation alone.
The object-only proof requires a successful object lookup.

## Classification and triage

This concerns the direct checked increment import. The earlier fix for
erased closure captures only covers closure transfer.

## Workaround

none

## Upstream tracking

none

## Resolution and regression

Fixed. Both `Fir.Wasm.Concrete.incrementReference` and
`Fir.Wasm.Emit.ResidentReferenceCount.heapBody` now treat the physical zero
sentinel (`Word32.zero`) as a no-op when `check = true` and continue trapping
with `expectedObject` / `unreachable` when `check = false`, matching
`decrementReferenceOnceFuel`, `ResidentRelease`, and `Spec.retains`.
`HeapRel.inc_value` and `CodeImage.inc_hostInvocation_of_nonScalar` cover both
objects and erased values; `FirTalos.ErasedIncrementProbe`,
`Fir/Wasm/Concrete/Examples.lean`, and
`integration/talos/artifact/resident-increment-client.mjs` check both checked
no-op and unchecked trap behavior.
