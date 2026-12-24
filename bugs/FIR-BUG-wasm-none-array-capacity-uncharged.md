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

The emitted array, byte array and string helpers allocate by capacity, which the
source heap does not record. `Contract.objectBytes` charged them by size only,
so no host that allocates like the emitted helpers satisfied `Contract.Frugal`,
and a run that `SmallRun` calls small could need any amount of memory.

The contract now charges doubling for arrays and byte arrays, and counts the
capacity that a program asks for. Copies of shared arrays and strings are open.

## Minimal reproduction

`bugs/repro/ArrayCapacityCharge.lean` compares the charge with the block size
that the emitted code computes:

- Covered now: `Array.push` on a full array, and `Array.mkEmpty 1000`.
- Open: a copy of a shared array with one element and capacity 1000 allocates
  4032 bytes. The charge is 56.
- Open: a push on a shared array with ten elements and capacity 20 reserves 42
  slots, which is more than twice the new size.
- Open: `String.append` reserves twice the length. The charge is smaller from 17
  bytes on. `USize.repr` always reserves 20 bytes, also for one digit.

## Exact commands

```sh
lake env lean bugs/repro/ArrayCapacityCharge.lean
```

## Expected semantics

`Frugal` and `TargetModel.roomy` say when a target may run out of memory. The
emitted helpers should satisfy them.

## Actual behavior

1. `ResidentArray.growCapacityBody` doubles. **Covered:** `objectBytes` charges
   8 bytes for each array element and 2 for each byte of a byte array.
2. `Array.mkEmpty`, `Array.emptyWithCapacity` and `ByteArray.emptyWithCapacity`
   allocate the requested capacity. **Covered:** `Frugal` and `SmallRun` count
   it. `SmallRun` reads the requests from the source trace.
3. A copy of a shared array (`sharedPushCapacityBody`, `replaceSharedArrayBody`)
   keeps the old capacity, or doubles it. `ByteArray` copies do the same. One
   large reservation is allocated again for each copy. **Open, in the emitter.**
4. `ResidentString.selectGrowthCapacity` doubles, and `USize.repr` reserves 20
   bytes. **Open, in the contract:** strings are still charged by length.

## Proof or differential evidence

The reproduction proves the arithmetic. `ContractProbes.reserved_covers` and
`ContractProbes.doubled_covers` prove that the charge covers a requested
capacity and up to `2 * n` slots for `n` elements. The capacities were found by
reading the emitters. No program was run.

## Semantic impact

Results are not affected. The promise about running out of memory is false for
programs that use the open operations. The private host in
`Fir/Compiler/PrimitiveHost.lean` still ignores the capacity requested by
`ByteArray.emptyWithCapacity`, so it does not describe the emitted helper.

## Classification and triage

The contract and the emitter disagreed about reserved memory. The maintainer
chose to count requested capacity in the contract, which keeps Lean's behavior.
Two steps remain:

1. The emitter chooses the capacity of a copy of a shared array or byte array
   from its size, with at most `2 * n` slots for `n` elements.
2. The contract charges a string `headerBytes + 2 * n + 24` for `n` bytes. This
   covers doubling and the 20 bytes of `USize.repr`. It needs the maintainer.

## Workaround

None. Do not assume `Frugal` for a host that models these helpers.

## Upstream tracking

None. Lean's runtime makes the same reservations and promises nothing about
memory.

## Resolution and regression

Open. The regression will be the proof that the array host is `Frugal` with the
capacities that the emitted code uses.
