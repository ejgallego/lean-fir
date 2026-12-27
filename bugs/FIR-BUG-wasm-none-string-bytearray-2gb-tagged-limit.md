---
id: FIR-BUG-wasm-none-string-bytearray-2gb-tagged-limit
status: confirmed
classification: compiler
lean-toolchain: leanprover/lean4:v4.37.1
lean-revision: 6be762c4573d467cf3159beda61a8e74cc269a36
phase: wasm
pass: none
discovered-by: invariant-check
first-seen: 2026-12-27
reproduction: bugs/repro/StringByteArray2GbTaggedLimit.lean
regression: none
---

# Summary

`ResidentString.allocateCapacityFunction` and `ResidentByteArray.allocateFunction`
allow byte capacities up to `2^32 - 40`, whereas `String.utf8ByteSize`,
`String.length`, and `String.Pos.next` unconditionally retype heap `Nat`
pointers (`≥ 2^31`) as `.tagged` (ABI corruption), and `ByteArray.size` traps
unmarked at `≥ 2^31`.

## Minimal reproduction

Inspect `Fir.Wasm.Emit.ResidentString.utf8ByteSizeFunction`,
`ResidentString.allocateCapacityFunction`, and
`ResidentByteArray.allocateFunction` vs `ResidentByteArray.sizeFunction`.

## Exact commands

```sh
lake build Fir
lake env lean bugs/repro/StringByteArray2GbTaggedLimit.lean
```

## Expected semantics

On Wasm32, `.tagged` carries at most `maxImmediatePayload = 2^31 - 1`. Either
`String` and `ByteArray` allocations should OOM-cap (`fir_heap_oom`,
`0xFFFFFFFF`) at `capacity ≤ 2^31 - 1` (matching `Array`, whose 4-byte slots
cap `size < 2^30`), or `String.{utf8ByteSize, length}` / `ByteArray.size` must
return `.tobject` rather than `.tagged`.

## Actual behavior

- `Fir/Wasm/Emit/ResidentString.lean:384-387` permits `capacity ≤ 0xFFFFFFD8`
  (`2^32 - 40`), yet `utf8ByteSizeFunction` (`:1279-1297`),
  `publicLengthFunction` (`:1780-1790`), and `positionNextFunction` (`:1792-1805`)
  call `makeNaturalName` (which allocates an even heap `Nat` pointer for values
  `≥ 2^31`) and retype it as `.tagged` without any `< 2^31` check, violating
  the `.tagged` ABI invariant.
- `Fir/Wasm/Emit/ResidentByteArray.lean:327-330` also permits `capacity ≤ 2^32 - 40`,
  while `loadSizeAndCheck` (`:483-491`) traps with plain `.unreachable` (no
  `0xFFFFFFFF` OOM mark) when `size ≥ 2^31`.

## Proof or differential evidence

`bugs/repro/StringByteArray2GbTaggedLimit.lean` verifies both that
`ResidentString.utf8ByteSizeFunction` has result kind `.tagged` while invoking
`makeNaturalName` without an `< 0x80000000` guard, and that
`ResidentString.allocateCapacityFunction` / `ResidentByteArray.allocateFunction`
check against `0xFFFFFFD8` (`> 2^31 - 1`).

## Semantic impact

Silently breaks `.tagged` ABI soundness on Strings `≥ 2 GiB` and causes
unmarked `.goesWrong` traps in `ByteArray.size` on `ByteArray`s `≥ 2 GiB` in
a 4 GiB Wasm32 address space, blocking general `CompilerV2Goal` proofs for
allocating `String`/`ByteArray` primitives.

## Classification and triage

W7 emitter bug in `Fir/Wasm/Emit/ResidentString.lean` and
`Fir/Wasm/Emit/ResidentByteArray.lean`.

## Workaround

none

## Upstream tracking

none

## Resolution and regression

unresolved
