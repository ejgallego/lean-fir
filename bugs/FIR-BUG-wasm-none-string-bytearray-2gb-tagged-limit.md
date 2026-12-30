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
`String.length`, `String.Pos.next`, and `ByteArray.size` declare result kind
`.tagged` while delegating to `ResidentNumeric.makeNaturalName` (which allocates
a 1-limb heap `Nat` pointer for values `≥ 2^31` and is sound when the source
provider expects `.tobject`, but violates `.tagged` if a caller relies on a
narrower `.tagged` source type).

*Update:* `ResidentByteArray.sizeFunctionFor`'s unmarked `.unreachable` trap at
`≥ 2^31` has been fixed to delegate to `ResidentNumeric.makeNaturalName` and
`ResidentByteArray.internalizeSelected` now checks `kindsRefine` (accepting
`.tobject` callers, matching `ResidentString.utf8ByteSizeFunction`). The
remaining `.tagged` vs `.tobject` helper-result-kind remark stays open here.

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
- `Fir/Wasm/Emit/ResidentByteArray.lean` also permits `capacity ≤ 2^32 - 40`;
  `sizeFunctionFor` previously trapped with plain `.unreachable` when `size ≥ 2^31`
  and is now aligned with `ResidentString.utf8ByteSizeFunction` (delegating to
  `ResidentNumeric.makeNaturalName` and accepting `.tobject` providers via
  `kindsRefine`).

## Proof or differential evidence

`bugs/repro/StringByteArray2GbTaggedLimit.lean` verifies both that
`ResidentString.utf8ByteSizeFunction` has result kind `.tagged` while invoking
`makeNaturalName` without an `< 0x80000000` guard, and that
`ResidentString.allocateCapacityFunction` / `ResidentByteArray.allocateFunction`
check against `0xFFFFFFD8` (`> 2^31 - 1`).

## Linked allocation proof-domain counterexamples

The earlier `stringAllocateCapacity_runs` / `byteArrayAllocate_runs` helper
premises did not match the newer emitter contract:

1. The old success premise `cap ≤ UInt32.size - 40` admits `cap = 2^31` and
   `size = 0`. A standalone successful run of the lower allocator for
   `align8 (32 + cap)` can satisfy `hAllocRun`, but the actual String and
   ByteArray wrappers check `cap > maxContainerBytes` before calling it and
   take the marked OOM branch. This contradicts the old wrapper success result.
2. The old in-bounds premise only required `addr + 32 ≤ pages * 65536`. With
   `cap = 8`, `size = 0`, one page, and `addr = 65504`, this premise holds
   exactly (`65536 ≤ 65536`) and the header fits. The post-capacity tail
   clear writes at `addr + 32 = 65536` and traps, because the allocated extent
   ends at `65544`. The old premise also omitted the required `addr % 8 = 0`
   fact for the emitted 64-bit stores.
3. There is also an IR-domain route to a `StringHeaderAt` value with capacity
   `2^31`: `ResidentLiteral.stringFunction` computes
   `align8 (headerBytes + bytes.length)`, checks only UInt32 fit, calls
   `ResidentAllocator.allocateName` directly, and writes that capacity into
   the String header. At `bytes.length = 2^31`, append with this left value
   and a distinct empty right value takes reuse, bypassing growth's
   `maxContainerBytes` check. Per-byte static stores make this a helper/IR
   domain witness rather than a runnable binary reproduction.

These are separate counterexamples to the old helper domain. The first is the
capacity limit; the second is the newly emitted zero-tail extent/alignment; the
third shows a consumer-domain value constructed outside the guarded allocator.
The linked allocation helpers must use the emitter's `maxContainerBytes`
success bound and carry the actual allocator's aligned full-block bounds into
their proofs. Consumers that admit `StringHeaderAt` values need to account for
the literal route as well.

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

Partially resolved: `ResidentByteArray.sizeFunctionFor` no longer traps unmarked
at `≥ 2^31` (delegates to `ResidentNumeric.makeNaturalName`, with `kindsRefine`
provider compatibility in `ResidentByteArray.internalizeSelected` and full
allocating `JointByteArraySize` proof over `tableHostIn`). The `.tagged` helper
signature vs `2^31` capacity limit remark remains open for legacy `.tagged`
source callers.

The model now has the limit: the heap relation bounds the size of a string and
the capacity of a byte array by `2^31 - 1`, a longer object exhausts memory, and
the linker rejects a longer string literal. The joint table covers the size
functions with a tagged result. This stays open until the emitted allocators
check the same limit.
