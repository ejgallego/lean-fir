---
id: FIR-BUG-wasm-none-nat-div-quadratic-memory
status: fixed
classification: compiler
lean-toolchain: leanprover/lean4:v4.37.1
lean-revision: 6be762c4573d467cf3159beda61a8e74cc269a36
phase: wasm
pass: none
discovered-by: proof
first-seen: 2026-12-27
reproduction: bugs/repro/nat-division-memory.mjs
regression: integration/talos/artifact/resident-nat-arithmetic-client.mjs
---

# Summary

`Nat.div` and `Nat.mod` on heap naturals take memory that grows with the square
of the operand size. The result is correct, but the memory exceeds any bound of
the form "size of the operands and the result". `Nat.mul` and `Int.negSucc` also
exceed the bound of one request, by a small amount.

## Minimal reproduction

`Nat.div (2 ^ 64000) 1`: the result has 8,040 bytes, and the call takes
8,080,040 new bytes.

## Exact commands

```sh
cd integration/talos/artifact && bash check.sh   # builds _build/resident-nat-arithmetic.wasm
cd ../../..
W=integration/talos/artifact/_build/resident-nat-arithmetic.wasm
node bugs/repro/nat-division-memory.mjs $W div '[["2^1000","1"],["2^4000","1"],["2^16000","1"],["2^64000","1"]]'
node bugs/repro/nat-division-memory.mjs $W mod '[["2^16000","2^15999"]]'
node bugs/repro/nat-division-memory.mjs $W mul '[["2^64","2^64"]]'
```

## Expected semantics

`Contract.Frugal` bounds the new memory of one request by the growth of the
source heap plus `requestBytes`. `NoExhaustionWithinHeadroom` says that a run
whose source heap stays within `floorBytes` does not exhaust.

## Actual behavior

| Call | New bytes | Bytes of the result |
| --- | --- | --- |
| `Nat.div (2^1000) 1` | 3,200 | 160 |
| `Nat.div (2^4000) 1` | 36,288 | 536 |
| `Nat.div (2^16000) 1` | 520,040 | 2,040 |
| `Nat.div (2^64000) 1` | 8,080,040 | 8,040 |
| `Nat.mod (2^16000) (2^15999)` | 518,000 | 0 |
| `Nat.mul (2^64) (2^64)` | 120 | 56 |

## Proof or differential evidence

The table is measured on the emitted artifact, at the exported heap frontier.
All results are correct. `genericDivStep` runs once for each bit of the dividend
and makes new objects for the doubled remainder and the doubled quotient. The
allocator reuses a released block only at its exact size, so the blocks of each
smaller size stay unused when the numbers grow.

The growth is about `n^2 / 512` bytes for a dividend of `n` bits. By this
formula a division of about 1,482,000 bits needs more than 4 GiB, while the
operand and the result together have less than 400 kB. That run was not made:
it is an extrapolation.

By reading only, not measured: `Int.negSucc (2^31)` takes 120 new bytes, because
two temporaries are not released.

## Semantic impact

`Nat.div` and `Nat.mod` do not satisfy `Contract.Frugal`, and by the
extrapolation a program that divides a large natural contradicts
`NoExhaustionWithinHeadroom`. No proof covers these helpers today. A table entry
for the joint binary theorem cannot be filled for them. `Nat.mul` breaks only
the bound of one request, and so do its callers `Int.mul` and `Nat.pow`.

## Classification and triage

W7 emitter, `Fir/Wasm/Emit/ResidentNatArithmetic.lean`, `genericDivStep`. A fix
allocates the quotient and one remainder buffer once, at their final size, and
divides in place, for example by schoolbook division on limbs. This also removes
the quadratic number of allocations. A larger bound in the contract is no
alternative, because the memory is not linear in the operands.

## Workaround

none

## Upstream tracking

none

## Resolution and regression

Fixed in `1316ab1cc` (cherry-picked from `3aa3b6e0e`, `phase2/fix-nat-div-mul-memory`).
`ResidentNatMultiplication.function` now uses exact-size Comba column-by-column
multiplication with zero temporary scratch and zero operand aliasing (ready for
a `JointTable` entry, verified in
`integration/talos/FirTalos/Binary/LinkerNatMulDiv.lean`). `divGenericFunction`
and `modGenericFunction` eliminate the quadratic bit-walker allocations:
single-limb divisors run in registers with zero remainder-buffer allocation, and
multi-limb divisors divide in place using a single divisor-sized (`nb`-limb)
temporary remainder buffer. Multi-limb `Nat.div`/`Nat.mod` remain outside
`JointTable` until `Contract.reservedBytes` accounts for that single `nb`-limb
remainder buffer (tracked in
`bugs/FIR-BUG-wasm-none-nat-mul-div-mod-pow-headroom-storeview-mismatch.md`).
