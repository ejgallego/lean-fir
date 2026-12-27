---
id: FIR-BUG-wasm-none-string-pos-raw-multilimb-trap
status: fixed
classification: compiler
lean-toolchain: leanprover/lean4:v4.37.1
lean-revision: d4ee54c35
phase: wasm
pass: none
discovered-by: refinement-proof
first-seen: 2026-12-26
reproduction: integration/talos/FirTalos/Binary/StringPosRawContract.lean
regression: integration/talos/FirTalos/Binary/StringPosRawContract.lean
---

# Summary

All five `String.Pos.Raw.*` Wasm-resident helpers (`rawGetFunction`,
`rawIsValidFunction`, `nextFunction`/`rawNextFunction`, `rawPrevFunction`, and
`extractFunction`/`rawExtractFunction` in `Fir/Wasm/Emit/ResidentString.lean`)
validate their `String.Pos.Raw` (`Nat`) position arguments via
`ResidentNumeric.validateNaturalName`, which only accepts immediate or 1-limb
`Nat` values (`< 2^64`). Any valid multi-limb `Nat` position (`≥ 2^64`) traps
unmarked (`"unreachable"`, leaving the heap frontier unchanged instead of
marking `oomFrontierMark`), whereas `scalarPrimitives` (`stringTable` in
`Fir/Compiler/PrimitiveTable.lean`) is total on all `String.Pos.Raw` values and
returns a well-defined result without trapping.

## Minimal reproduction

Any Tier-1 `Accepted` program calling any of the five total `stringTable`
primitives on `s = "a"` with a valid multi-limb `Nat` position `p = ⟨2^64⟩`:

- `String.Pos.Raw.get "a" ⟨2^64⟩` → Lean returns `'A'` (`65 : UInt32`); emitted Wasm traps unmarked (`"unreachable"`).
- `String.Pos.Raw.isValid "a" ⟨2^64⟩` → Lean returns `false` (`0 : UInt8`); emitted Wasm traps unmarked (`"unreachable"`).
- `String.Pos.Raw.next "a" ⟨2^64⟩` → Lean returns `⟨2^64 + 1⟩`; emitted Wasm traps unmarked (`"unreachable"`).
- `String.Pos.Raw.prev "a" ⟨2^64⟩` → Lean returns `⟨2^64 - 1⟩`; emitted Wasm traps unmarked (`"unreachable"`).
- `String.Pos.Raw.extract "a" ⟨0⟩ ⟨2^64⟩` → Lean returns `"a"`; emitted Wasm traps unmarked (`"unreachable"`).

By contrast, `ByteArray.emptyWithCapacity (2^64)` (`ResidentByteArray.emptyWithCapacityFunction`)
validates multi-limb `Nat` capacities inline and routes them cleanly through
`ResidentAllocator.oomTrapName`, setting `oomFrontierMark` (`0xFFFFFFFF`).

## Exact commands

From the repository root, after `make talos-setup`:

```sh
export LAKE_CACHE_DIR="$(bash "$(git rev-parse --show-toplevel)/scripts/fir-lake-cache-path.sh")" LAKE_ARTIFACT_CACHE=true LAKE_RESTORE_ARTIFACTS=true
lake -d .deps/talos-434/project build FirTalos.Binary.StringPosRawContract
```

## Expected semantics

All five `String.Pos.Raw.*` entries in `Fir/Compiler/PrimitiveTable.lean`
(`stringTable`, lines 323–327) are total functions on `String.Pos.Raw` (which
wraps arbitrary `Nat`), with no proof argument:

- `String.Pos.Raw.get s p` returns `'A'` for every `p.byteIdx ≥ s.utf8ByteSize`.
- `String.Pos.Raw.isValid s p` returns `false` for every `p.byteIdx > s.utf8ByteSize`.
- `String.Pos.Raw.next s p` returns `⟨p.byteIdx + 1⟩` for every `p.byteIdx ≥ s.utf8ByteSize`.
- `String.Pos.Raw.prev s p` returns `⟨p.byteIdx - 1⟩` for every `p.byteIdx > s.utf8ByteSize`.
- `String.Pos.Raw.extract s b e`: returns `""` when `b ≥ s.utf8ByteSize` or `e ≤ b`;
  for `b < s.utf8ByteSize` at a valid UTF-8 boundary and `e ≥ s.utf8ByteSize`,
  clamps `e` to `s.utf8ByteSize` and extracts `[b, s.utf8ByteSize)`.

None of these five operations should trap unmarked on valid multi-limb `Nat`
positions (`≥ 2^64`).

## Actual behavior

All five helpers in `Fir/Wasm/Emit/ResidentString.lean` call
`validateNatural` → `ResidentNumeric.validateNaturalName`
(`Fir/Wasm/Emit/ResidentNumeric.lean:159-170`) before branching on the position:

- `extractFunction` (`ResidentString.lean:1245-1246`) and `rawExtractFunction` (`1349`)
- `nextFunction` (`ResidentString.lean:1311`) and `rawNextFunction` (`1354`)
- `rawIsValidFunction` (`ResidentString.lean:1402`)
- `rawGetFunction` (`ResidentString.lean:1435`)
- `rawPrevFunction` (`ResidentString.lean:1463`)

`ResidentNumeric.validateNaturalName` checks `allocationBytes == 40` and
`aux1 == 1` with plain `trapUnlessTrue` (`.unreachable`), without writing
`oomFrontierMark`. On any valid live multi-limb `Nat` (`aux1 ≥ 2`), execution
traps immediately with `.Trap b "unreachable"` and unmodified frontier, which
`BinaryModel.trappedBehavior` classifies as `.goesWrong`.

## Proof or differential evidence

1. **General machine-checked trap theorems** in `FirTalos.Binary.LinkerStringPosRaw`
   and `FirTalos.Binary.StringPosRawContract`:
   - `validateNatural_multilimb_traps` + `natMultiLimbAt_of_heapRel`
   - `rawGet_multilimb_traps`, `rawIsValid_multilimb_traps`,
     `next_multilimb_traps`, `rawNext_multilimb_traps`,
     `rawPrev_multilimb_traps`, `extract_multilimb_begin_traps`,
     `extract_multilimb_end_traps`, `rawExtract_trap_of_extract`
   - `rawPos_multilimb_counterexample_lean_values` (exact Lean `scalarPrimitives` outputs on `"a"` and `2^64`)
2. **Executable compiled-binary Talos witnesses** (`#guard` checks) in
   `integration/talos/FirTalos/Binary/StringPosRawContract.lean` compiling each
   primitive through `typedBinaryBackend.compile`, decoding the Wasm binary, and
   observing unmarked `.Trap` with unchanged frontier on `2^64` (contrasted with
   `ByteArray.emptyWithCapacity (2^64)` which traps with `frontier == 0xFFFFFFFF`).

## Semantic impact

Falsifies unrestricted `MeetsContract binaryModel` for Tier-1 programs using
`String.Pos.Raw.{get, isValid, next, prev, extract}` on unrestricted `Nat`
positions (`≥ 2^64`). Sound refinement holds on the 64-bit position domain
(`p.byteIdx < 2^64`, and unconditionally on immediate positions
`p.byteIdx ≤ maxImmediatePayload`), as proved in `StringPosRawContract.lean`.

## Classification and triage

W7 emitter bug in `Fir/Wasm/Emit/ResidentString.lean` (`rawGetFunction`,
`rawIsValidFunction`, `nextFunction`, `rawPrevFunction`, `extractFunction`).
Distinct from `FIR-BUG-wasm-none-string-pos-multilimb-nat` (which covers
`String.getUTF8Byte` / `String.decodeChar`, where out-of-bounds positions are
already guarded by proof arguments) and from `FIR-BUG-wasm-none-string-pushn-multilimb-oom`
(which was a missing OOM mark on an unallocatable repeat count). Here, all five
operations are total and semantically well-defined on multi-limb `Nat` positions:
`get`/`isValid`/`extract` can treat any valid multi-limb `Nat` (`count > 1`)
as `> s.utf8ByteSize` (never needing to allocate), while `next`/`prev` can
delegate `count > 1` directly to `ResidentBigNumeric.{Nat.add, Nat.sub}` (just
as they already do when `highLocal ≠ 0`).

## Workaround

Restrict `String.Pos.Raw` arguments to 64-bit (`< 2^64`) or immediate
(`≤ maxImmediatePayload`) positions.

## Upstream tracking

none

## Resolution and regression

Fixed in `Fir/Wasm/Emit/ResidentString.lean` (commit `d5b2cc962`, jointly with
`FIR-BUG-wasm-none-string-pos-multilimb-nat`): `extractFunction`, `nextFunction`,
`rawIsValidFunction`, `rawGetFunction`, and `rawPrevFunction` (as well as
`offsetOfPosFunction`) now validate `Nat` position arguments via
`ResidentBigNumeric.validateNaturalName` and decode them via `loadPositionParts`
(branching on `ResidentBigNumeric.naturalCountName > 1` so multi-limb positions
`≥ 2^64` take the out-of-bounds / big-numeric paths without calling one-limb
`ResidentNumeric.validateNaturalName`).

Machine-checked all-`Nat` regression proofs and executable compiled-binary
Talos `#guard` probes in `integration/talos/FirTalos/Binary/StringPosRawContract.lean`
(`rawGet_runs`, `rawIsValid_runs`, `next_general_runs`, `rawPrev_general_runs`,
`extract_runs`, `scalarHelperOperation_rawGet`, `scalarHelperOperation_rawIsValid`,
and compiled-binary probes on `s = "a"`, `p = 2^64`) verify that all five
`String.Pos.Raw.*` helpers now return exact Lean results (`'A'`, `false`,
`2^64 + 1`, `2^64 - 1`, `"a"` / `""`) for all canonical `Nat` positions including
multi-limb `p ≥ 2^64`.
