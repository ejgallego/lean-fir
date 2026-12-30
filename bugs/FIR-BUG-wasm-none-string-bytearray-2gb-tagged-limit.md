---
id: FIR-BUG-wasm-none-string-bytearray-2gb-tagged-limit
status: fixed
classification: compiler
lean-toolchain: leanprover/lean4:v4.37.1
lean-revision: 6be762c4573d467cf3159beda61a8e74cc269a36
phase: wasm
pass: none
discovered-by: invariant-check
first-seen: 2026-12-27
reproduction: bugs/repro/StringByteArray2GbTaggedLimit.lean
regression: integration/talos/FirTalos/Binary/LinkerStringPosRaw.lean
---

# Summary

On Wasm32, a resident string or byte array could have a byte count too
large for its size helper's `.tagged` result. The allocators now enforce the
same limit as the heap relation, including when a block is reused.

## Minimal reproduction

On the original emitter, inspect the capacity check in
`ResidentString.allocateCapacityFunction` and `ResidentByteArray.allocateFunction`.
A length and capacity of `2^31` passed that check. The size itself needs a
heap-backed `Nat` and cannot be returned as an immediate.

## Exact commands

```sh
lake build +Fir.Wasm.Emit.ResidentString:olean +Fir.Wasm.Emit.ResidentByteArray:olean
lake env lean bugs/repro/StringByteArray2GbTaggedLimit.lean
make talos-setup
lake -d .deps/talos-434/project build FirTalos.Binary.LinkerStringPosRaw
```

## Expected semantics

`String.utf8ByteSize`, `String.length`, `String.Pos.next` and `ByteArray.size`
must stay within the maximum immediate payload, `2^31 - 1`. Larger requested
capacities must take the marked allocation failure path.

## Actual behavior

The previous byte limit was `2^32 - 40`. A successful allocation in the
gap could make a size helper return a heap address where the caller expected
a tagged immediate. An earlier version of `ByteArray.size` also used an
unmarked trap for oversized values. The helper now delegates to
`ResidentNumeric.makeNaturalName`. `JointByteArraySize` covers its execution
on related stores. The capacity bound makes the tagged result precise.

## Proof or differential evidence

The regression probe checks the unsigned capacity comparison and its
branch to `ResidentAllocator.oomTrapName` in both emitted wrappers. It also
checks growth immediately below and at the first capped doubling. Looking
for the literal `0x80000000` alone misses the fix because the comparison
uses the maximum representable value, `0x7fffffff`.

## Linked allocation proof-domain counterexamples

Before the fixes, the `stringAllocateCapacity_runs` / `byteArrayAllocate_runs` helper
premises did not match the updated emitter contract.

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
3. There was also an IR-domain route to a `StringHeaderAt` value with capacity
   `2^31`. `ResidentLiteral.stringFunction` computed
   `align8 (headerBytes + bytes.length)`, checked only UInt32 fit, called
   `ResidentAllocator.allocateName` directly, and wrote that capacity into
   the String header. At `bytes.length = 2^31`, append with this left value
   and a distinct empty right value took reuse, bypassing growth's
   `maxContainerBytes` check. This example concerns the helper's input
   domain. Emitting a static store per byte precluded a runnable binary reproduction.

The literal path is now bounded at construction by
`ResidentLiteral.checkedByteCount`. Boundary checks at its definition
exercise both `2^31 - 1` and `2^31` without creating a multi-gigabyte literal.

## Semantic impact

The previous allocation domain could invalidate the `.tagged` ABI promise
or turn exhaustion into an unmarked trap. The success proofs now require
the capacity limit, alignment and bounds on the full allocation.

## Classification and triage

Compiler defect in the resident Wasm32 container helpers.

## Workaround

None required after the fix.

## Upstream tracking

None.

## Resolution and regression

`ResidentContainerLayout.maxContainerBytes` is the maximum capacity for
both wrappers. Growth clamps a doubled capacity to that bound. The helper
checks the required size separately. `LinkerStringPosRaw` proves
`stringAllocateCapacity_oom_cap_runs` and `byteArrayAllocate_oom_cap_runs`
for every representable oversized capacity and each valid length at most
that capacity. Both executions reach the marked trap in the actual wrapper.
The corresponding success proofs cover the aligned tail clear.
