---
id: FIR-BUG-contract-frugal-host-allocating-primitive
status: fixed
classification: fir-semantics
lean-toolchain: leanprover/lean4:v4.37.0-rc2
lean-revision: 97c12b4b3a30da846df0acb6ea9bedffa21428ea
phase: wasm
pass: none
discovered-by: proof
first-seen: 2026-12-24
reproduction: Fir/Compiler/PrimitiveHeadroom.lean
regression: Fir/Compiler/PrimitiveHeadroom.lean
---

# Summary

`Contract.Frugal` asks that a host never runs out of memory, on any related
heap. The heap may be full. A host that answers a primitive with a new object
cannot meet this. The headroom guarantee assumes a frugal host, so it says
nothing about a program that declares such a primitive.

## Minimal reproduction

One live string of 4294966240 bytes fills the address space above the reserved
1024 bytes. On this heap, a call of `Nat.pow 2 y` with `y` at least 9984 needs
an object of more than 1024 bytes. No free range is that large.

## Exact commands

```sh
lake build Fir.Compiler.PrimitiveHeadroom
```

## Expected semantics

A small run of a program that uses `Nat.pow` does not exhaust memory when the
host itself behaves well. The hypothesis on the host must have a model.

## Actual behavior

No host satisfies `OracleRel` and `Frugal` together for such a program.

## Proof or differential evidence

`pow_not_frugal` proves this for `LiveMappedHeapRel`, for every module in which
the request is well formed and every source host that gives `Nat.pow` its Lean
meaning.

## Semantic impact

`TargetModel.roomy` holds vacuously for these programs. The hosted
`chargedBudget` contains `Frugal`, so `NoExhaustionWithinHeadroom` is vacuous
for them as well. Refinement, the first part of `MeetsContract`, does not use
`Frugal` and is not affected. The earlier table with only `String.decEq` is
not affected either, since that primitive allocates nothing.

## Classification and triage

The contract is too strong in one hypothesis. Compiled code is not at fault.

## Workaround

None.

## Upstream tracking

None.

## Resolution and regression

Fixed in the Q1–Q4 Contract Freeze. `Contract.Frugal` in
`Fir/Compiler/Contract.lean` now forbids exhaustion whenever the source call
succeeds and the remaining linear memory above `mem.heapCursor` holds the
source heap growth (`mem.heapCursor + heapBytes h' ≤ wordModulus + heapBytes h`).
`Fir/Compiler/PrimitiveHost.lean` proves `leafHost_frugal`,
`withPublicHost_frugal`, and `scalar_frugal` directly from `leafHost_room`, and
`Fir/Compiler/PrimitiveHeadroom.lean` verifies both that full-heap `Nat.pow`
calls must exhaust (`pow_must_exhaust_on_full_heap`) and that a related frugal
host exists for the whole scalar primitive table (`pow_has_frugal_host`).
