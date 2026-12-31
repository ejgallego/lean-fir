---
id: FIR-BUG-wasm-none-string-reuse-2gb-bypass
status: fixed
classification: compiler
lean-toolchain: leanprover/lean4:v4.37.1
lean-revision: 2ff995da09042cf09b01b8421b606725a5d428ff
phase: wasm
pass: none
discovered-by: proof
first-seen: 2026-12-31
reproduction: Fir/Wasm/Emit/ResidentString.lean
regression: integration/talos/FirTalos/Binary/LinkerStringWrite.lean
---

# Summary

`ResidentString.capacityFunction` returned the raw 8-byte-aligned payload
extent `headerAllocationBytes - 32` without clamping to
`ResidentContainerLayout.maxContainerBytes` (`2^31 - 1`). For an exclusive
string allocated at capacity `2^31 - 1`, 8-byte alignment rounded
`allocationBytes` up to `2^31 + 32`, exposing a 1-byte reuse bypass in
`String.Internal.append` and `String.Internal.pushn` that produced a live
string of byte length `2^31`.

Related prior card: `FIR-BUG-wasm-none-string-bytearray-2gb-tagged-limit`.

## Minimal reproduction

1. Allocate a string at the maximum allowed capacity
   `cap = ResidentContainerLayout.maxContainerBytes = 2^31 - 1 = 2147483647`.
   `ResidentString.allocateCapacityFunction` accepts `cap ≤ maxContainerBytes`
   and stores `allocationBytes = align8 (32 + (2^31 - 1)) = 2^31 + 32`.
2. Call `String.Internal.append s "a"` (or `String.Internal.pushn s 'a' 1`)
   where `s` is exclusive (`flags = liveFlag`, `refCount = 1`) with
   `s.utf8ByteSize = 2^31 - 1`.
3. `ResidentString.capacityFunction` computed `allocationBytes - 32 = 2^31`,
   exceeding `maxContainerBytes` by 1 byte.
4. `ResidentString.selectReusable` checked only `exclusive == 1` and
   `!(capacity < totalLength)`. Since `2^31 < 2^31` is false, it took the
   in-place reuse path instead of falling through to `selectGrowthCapacity`'s
   `maxContainerBytes` OOM guard, writing `totalLength = 2^31` into
   `headerAux1Offset`.

## Exact commands

```sh
lake build Fir.Wasm.Emit.ResidentString
make talos-setup
lake -d .deps/talos-434/project build FirTalos.Binary.LinkerStringWrite
```

## Expected semantics

Every resident string byte length must stay at most
`ResidentContainerLayout.maxContainerBytes = maxImmediatePayload = 2^31 - 1`,
as required by `SpecHeap.ObjectRel` and the `.tagged` return ABI of
`String.utf8ByteSize` and `String.length`. Any `String.Internal.append` or
`String.Internal.pushn` whose total UTF-8 byte length exceeds `2^31 - 1` must
reject in-place reuse and take the marked OOM trap path (`oomFrontierMark`).

## Actual behavior

Before the fix, `ResidentString.capacityFunction` returned `2^31` for a string
allocated at capacity `2^31 - 1`. Both `appendFunction` and `pushnFunction`
could then reuse the block in place to reach length `2^31`, bypassing
`selectGrowthCapacity`'s `maxContainerBytes` check.

Sibling containers (`ResidentByteArray` and `ResidentArray`) are not affected
because both store logical capacity explicitly in `headerAux2Offset` rather
than deriving it from `headerAllocationBytesOffset - headerBytes`.

## Proof or differential evidence

Discovered while proving `String.Internal.append` refinement against
`SpecHeap.ObjectRel`: the old `LinkerStringWrite.internalAppend_oom_overcap_runs`
and `pushn_oom_overcap_runs` required a separate `hNotReuse` hypothesis
that could not be discharged from `maxContainerBytes < totalLength` alone when
`hdr.allocationBytes = 2^31 + 32`.

After clamping `ResidentString.capacityFunction` to
`min (allocationBytes - headerBytes) maxContainerBytes`, `LinkerStringWrite`
proves:
- `capacity_runs`: `fir_string_capacity` always returns
  `min (hdr.allocationBytes.toNat - headerBytes) maxContainerBytes`;
- `internalAppend_oom_overcap_runs` and `pushn_oom_overcap_runs`
  without any `hNotReuse` premise, unconditionally reaching the marked OOM trap
  whenever `maxContainerBytes < totalLength`.

## Semantic impact

Without the clamp, an in-place string append/push could create a live string
violating `SpecHeap.ObjectRel` (`(stringUtf8Bytes s).length ≤ maxImmediatePayload`),
causing subsequent `.tagged` size helpers to fail the tagged-immediate bound.
Under a future size-class allocator that rounds `allocationBytes` further above
`headerBytes + capacity`, deriving capacity without clamping would widen the
bypass beyond 1 byte.

## Classification and triage

Compiler defect in `Fir/Wasm/Emit/ResidentString.lean` (`capacityFunction`).

## Workaround

None required after the fix.

## Upstream tracking

None.

## Resolution and regression

`ResidentString.capacityFunction` now clamps its computed capacity to
`ResidentContainerLayout.maxContainerBytes` at the source (`min (allocationBytes - 32) maxContainerBytes`).
Regression coverage:
- `#guard` in `Fir/Wasm/Emit/ResidentString.lean` checks that
  `capacityFunction.body` enforces `maxContainerBytes`;
- `integration/talos/FirTalos/Binary/LinkerStringWrite.lean` proves
  `capacity_runs`, `internalAppend_reuse_runs`, `internalAppend_alloc_runs`,
  `internalAppend_oom_overcap_runs`, `pushn_reuse_runs`,
  `pushn_alloc_runs`, and `pushn_oom_overcap_runs` against the
  clamped `capacityFunction`.
