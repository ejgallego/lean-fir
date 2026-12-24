---
id: FIR-BUG-wasm-none-array-capacity-uncharged
status: confirmed
classification: fir-semantics
lean-toolchain: leanprover/lean4:v4.37.1
lean-revision: 78f3e2cfc3289d521a7a045739d9f4d0eea95dca
phase: wasm
pass: none
discovered-by: refinement-proof
first-seen: 2026-12-24
reproduction: bugs/repro/ArrayCapacityCharge.lean
regression: none
---

# Summary

`Contract.objectBytes` charges an array by its size. The emitted array helpers
allocate by capacity, which the source heap does not record. So no host that
allocates like the emitted helpers satisfies `Contract.Frugal`, and a run that
`SmallRun` calls small can need any amount of memory.

## Minimal reproduction

`bugs/repro/ArrayCapacityCharge.lean` compares the charge with the block size
that the emitted code computes:

- `Array.push` on a full array of `n` elements reserves `2 * (n + 1)` slots:
  `40 + 8 * n` bytes. The charge is `48 + 4 * (n + 1)`. The block is larger from
  `n = 4` on, and the difference has no bound.
- `Array.mkEmpty 1000` allocates 4032 bytes. The charge is 48.

## Exact commands

```sh
lake env lean bugs/repro/ArrayCapacityCharge.lean
```

## Expected semantics

`Frugal` and `TargetModel.roomy` say when a target may run out of memory. The
emitted helpers should satisfy them.

## Actual behavior

There are three causes in `Fir/Wasm/Emit/ResidentArray.lean`:

1. `growCapacityBody` doubles. The factor is constant, but `objectBytes` does
   not allow for it.
2. A copy of a shared array (`sharedPushCapacityBody`, `replaceSharedArrayBody`)
   keeps the old capacity. One large reservation is allocated again for each
   copy, however few elements the array has.
3. `Array.mkEmpty` and `Array.emptyWithCapacity` allocate the requested capacity.
   `ByteArray.emptyWithCapacity` does the same.

## Proof or differential evidence

`uncharged` in the reproduction proves cause 1 for all `n ≥ 4`. Causes 2 and 3
were found by reading the emitters. No program was run.

## Semantic impact

Results are not affected. The promise about running out of memory is false for
programs that use these operations. The private host in
`Fir/Compiler/PrimitiveHost.lean` is `Frugal` for `ByteArray.emptyWithCapacity`
only because it ignores the requested capacity, so it does not describe the
emitted helper.

## Classification and triage

The contract and the emitter disagree about reserved memory. Proposal:

1. Charge arrays and byte arrays for doubling. For arrays, `48 + 8 * size` is
   enough once copies are fixed.
2. Choose the capacity of a shared copy from its size.
3. For requested capacities, either count the request in `Frugal` and `SmallRun`,
   which keeps Lean's behavior, or limit the request in the emitter.

Items 1 and 3 may change `Contract.lean` and need the maintainer.

## Workaround

None. Do not assume `Frugal` for a host that models these helpers.

## Upstream tracking

None. Lean's runtime makes the same reservations and promises nothing about
memory.

## Resolution and regression

Open. The regression will be the proof that the array host is `Frugal` with the
capacities that the emitted code uses.
