---
id: FIR-BUG-wasm-none-require-list-cons-exact-allocation-trap
status: fixed
classification: compiler
lean-toolchain: leanprover/lean4:v4.37.1
lean-revision: 449585dd57a67b48e47c75fb38f4572f4e167b26
phase: wasm
pass: none
discovered-by: proof
first-seen: 2027-01-01
reproduction: integration/talos/artifact/resident-array-client.mjs
regression: integration/talos/artifact/resident-string-client.mjs
---

# Summary

`ResidentArray.requireListCons` (`Fir/Wasm/Emit/ResidentArray.lean`) and
`ResidentString.requireListCons` (`Fir/Wasm/Emit/ResidentString.lean`) checked
`headerAllocationBytesOffset == 40` instead of `≥ 40`. Any `List.cons`
constructor allocated by reusing a larger freed block (`allocationBytes > 40`)
satisfies `SpecBridge.SpecCtorCellRel` (`specCtorAllocationBytes ≤ hdr.allocationBytes.toNat`)
yet trapped in `Array.mk` and `String.ofList`.

## Minimal reproduction

1. Construct a valid live `List.cons` constructor header (`kind = constructor`,
   `tag = 1`, `arity = 2`, `usizeFields = 0`, `scalarBytes = 0`) backed by a
   larger reused heap block (e.g. `allocationBytes = 56` or `64`).
2. Pass it to `fir_ext_Array_mk` or `fir_ext_String_ofList`.
3. `requireListCons` checked `allocationBytes == 40` and executed `unreachable`.

## Exact commands

```sh
lake build Fir.Wasm.Emit.ResidentArray Fir.Wasm.Emit.ResidentString
bash integration/talos/artifact/check.sh
lake -d .deps/talos-434/project build FirTalos.Binary.LinkerStringWrite
```

## Expected semantics

`requireListCons` must accept any live `List.cons` constructor whose
`allocationBytes ≥ 40` (`headerBytes + 2 * objectSlotBytes`), matching
`SpecBridge.SpecCtorCellRel`, and trap only when `allocationBytes < 40`.

## Actual behavior

Both `ResidentArray.requireListCons` and `ResidentString.requireListCons`
trapped whenever `allocationBytes ≠ 40`, rejecting valid `List.cons` cells that
reused a larger freed block.

## Proof or differential evidence

Caught while connecting `String.ofList` (`LinkerStringWrite.ListCharAt` /
`wp_requireListCons`) to `SpecBridge.SpecCtorCellRel`, which only guarantees
`specCtorAllocationBytes c ≤ hdr.allocationBytes.toNat` (inequality, not exact
equality) so larger reused blocks remain valid constructors.

## Semantic impact

Causes spurious traps (`unreachable`) in `Array.mk` and `String.ofList` on
valid `List.cons` nodes allocated in larger reused blocks, blocking refinement
against `SpecHeap.ObjectRel` / `SpecBridge.SpecCtorCellRel`.

## Classification and triage

Wasm emitter bug in `Fir/Wasm/Emit/ResidentArray.lean` (`requireListCons`) and
`Fir/Wasm/Emit/ResidentString.lean` (`requireListCons`).

## Workaround

none

## Upstream tracking

none

## Resolution and regression

Fixed in `Fir/Wasm/Emit/ResidentArray.lean` and
`Fir/Wasm/Emit/ResidentString.lean` by replacing `allocationBytes == 40` with
`trapWhenTrue (allocationBytes <u 40)`. Updated `LinkerStringWrite.ListCharAt`,
`requireListConsProg`, and `wp_requireListCons` to require
`headerBytes + 2 * objectSlotBytes ≤ hdr.allocationBytes.toNat`. Regressed with
`#guard` checks in both emitter files and oversized (`> 40B`) + undersized
(`< 40B`) V8 tests in `integration/talos/artifact/resident-array-client.mjs`
and `integration/talos/artifact/resident-string-client.mjs`.
