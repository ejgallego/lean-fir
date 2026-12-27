---
id: FIR-BUG-wasm-none-usize-repr-storeview-capacity-mismatch
status: fixed
classification: fir-semantics
lean-toolchain: leanprover/lean4:v4.37.1
lean-revision: 78f3e2cfc3289d521a7a045739d9f4d0eea95dca
phase: wasm
pass: none
discovered-by: refinement-proof
first-seen: 2026-12-26
reproduction: integration/talos/FirTalos/Binary/LinkerFixedWidthNat.lean
regression: integration/talos/artifact/resident-string-client.mjs
---

# Summary

`ResidentString.usizeReprFunction` always allocates a 56-byte string buffer via
`allocateCapacityName` with fixed capacity `20` (`align8 (32 + 20) = 56`),
whereas the hosted concrete primitive `leafHost` / `Concrete.allocateString`
allocates only `align8 (32 + s.utf8ByteSize) ≤ 48` bytes for every 32-bit
`USize` (`40` bytes for `0..99999999` and `48` bytes for `100000000..4294967295`).

Although `bugs/FIR-BUG-wasm-none-array-capacity-uncharged.md` widened
`Contract.objectBytes` to cover the 56-byte charge in `SmallRun`, the concrete
host `leafHost` / `allocateString` in `Fir/Compiler/PrimitiveHost.lean` and
`Fir/Wasm/Concrete/MemoryState.lean` still allocates exact-size string blocks
(40 or 48 bytes). As a result, `ResidentString.usizeReprFunction` cannot refine
`scalarExternalTarget` under `HostedStoreRel` / `StoreView`: both the heap
frontier / free-list bucket and the OOM boundary disagree for every 32-bit
`USize` input.

## Minimal reproduction

Take `x = 0#32 : BitVec 32` (`USize`), decimal representation `"0"` (`1` UTF-8
byte), and any `StoreView start g` state with empty released lists and
`heapCursor = wordModulus - 48`:

- `ResidentString.usizeReprFunction` requests `align8 (headerBytes + 20) = 56`
  bytes from `ResidentAllocator.allocateFunction`, which overflows `wordModulus`
  and traps with `oomFrontierMark`.
- `Concrete.allocateString` / `leafHost` requests `align8 (headerBytes + 1) = 40`
  bytes, which fits strictly below `wordModulus` (`wordModulus - 48 + 40 < wordModulus`)
  and returns `.ok`.
- Even when both fit (e.g. `heapCursor = heapBase`), the emitted Wasm advances
  the frontier (or unlinks a free-list bucket) by `56` bytes while `allocateString`
  advances by `40` bytes, breaking `StoreView`'s frontier and free-list equality.

## Exact commands

```sh
make talos-setup
export LAKE_CACHE_DIR="$(bash scripts/fir-lake-cache-path.sh)" LAKE_ARTIFACT_CACHE=true LAKE_RESTORE_ARTIFACTS=true
lake -d .deps/talos-434/project build FirTalos.Binary.LinkerFixedWidthNat
```

## Expected semantics

Every resident helper for a `scalarTable` primitive that participates in
`HostedStoreRel` / `StoreView` binary refinement must match the allocation block
size (and therefore free-list bucket, frontier advance, and OOM threshold) of
its concrete host model in `Fir/Compiler/PrimitiveHost.lean`.

## Actual behavior

- `ResidentString.usizeReprFunction` (`Fir/Wasm/Emit/ResidentString.lean`)
  unconditionally calls `allocateCapacityName` with `byteSize = 0`,
  `capacity = 20`, producing a `56`-byte block (`headerBytes = 32`,
  `align8 (32 + 20) = 56`) for all `USize` inputs, including `0`.
- `Concrete.allocateString` (`Fir/Wasm/Concrete/MemoryState.lean`), called by
  `leafHost` (`Fir/Compiler/PrimitiveHost.lean`), allocates
  `align8 (headerBytes + s.utf8ByteSize)`, which is `40` bytes for 1–8 decimal
  digits and `48` bytes for 9–10 decimal digits (the maximum for 32-bit `USize`).
- No 32-bit `USize` input has `align8 (32 + x.toNat.repr.utf8ByteSize) = 56`.

## Proof or differential evidence

Mechanized counterexample theorems in
`integration/talos/FirTalos/Binary/LinkerFixedWidthNat.lean`:

- `usizeRepr_allocationBytes_eq_56`: `align8 (headerBytes + 20) = 56`.
- `allocateString_zero_bytes_eq_40`: `align8 (headerBytes + "0".utf8ByteSize) = 40`.
- `allocateString_usize_bytes_le_48`: for every `x : BitVec 32`,
  `align8 (headerBytes + x.toNat.repr.utf8ByteSize) ≤ 48` (strictly `< 56`).
- `usizeRepr_frontier_and_oom_mismatch`: at `x = 0#32`, `heapCursor = wordModulus - 48`,
  `heapCursor + 40 < wordModulus` (host succeeds) while
  `wordModulus ≤ heapCursor + 56` (Wasm OOM-traps), and the allocation sizes
  `40 ≠ 56` diverge at every frontier.

## Semantic impact

Observable string values (`"0"`, ..., `"4294967295"`) are unaffected when memory
is plentiful. However, `StoreView` / `HostedStoreRel` refinement of
`ResidentString.usizeReprFunction` against `scalarExternalTarget` (`leafHost`)
is mathematically unprovable without either:

1. emitting exact-size (or 10-byte-max, exact-length) allocation in
   `ResidentString.usizeReprFunction` (two-pass digit count + `allocateString`
   matching `Concrete.allocateString`), or
2. updating the concrete host `leafHost` / `allocateLeaf` contract for
   `USize.repr` (and `String` capacity-bearing primitives generally, cf.
   `bugs/FIR-BUG-wasm-none-array-capacity-uncharged.md`) to allocate with the
   same 20-byte capacity and reuse-aware `allocateIn`.

## Classification and triage

`fir-semantics`: contract/host vs emitter allocation-size discrepancy (related to
`bugs/FIR-BUG-wasm-none-array-capacity-uncharged.md`). Requires a root/W7 design
decision on whether to align `ResidentString.usizeReprFunction` to exact-size
allocation or extend `leafHost` to model capacity reservations and free-list
reuse.

## Workaround

None for `StoreView` / `HostedStoreRel` refinement of `USize.repr`. Do not
include `USize.repr` in exact-frontier `leafHost` binary contracts until the
allocation-size contract is aligned.

## Upstream tracking

None (FIR Wasm emitter and concrete host contract).

## Resolution and regression

Fixed in `Fir/Wasm/Emit/ResidentString.lean` (`usizeReprFunction`): replaced the
fixed 20-byte (`56`-byte block) allocation and 64-bit subtraction loop with a
two-pass 32-bit decimal renderer that first counts the exact ASCII digit length
`len ∈ [1..10]`, allocates an exact-size string via `allocateCapacityName(len, len)`
(`40` bytes for `0..99999999`, `48` bytes for `100000000..4294967295`, matching
`Concrete.allocateString`), and writes the ASCII decimal digits backward from
`len - 1` down to `0`.

Verified by:
- Exact-size Wasm refinement and `StoreView` / `allocateIn (allocateString · x.toNat.repr)`
  proofs in `integration/talos/FirTalos/Binary/LinkerFixedWidthNat.lean` and the
  unconditional allocating `HelperEntry tablePrimitives tableHostIn` in
  `integration/talos/FirTalos/Binary/JointUSizeRepr.lean`.
- Exact 40B/48B allocation regression assertions in
  `integration/talos/artifact/resident-string-client.mjs`.
