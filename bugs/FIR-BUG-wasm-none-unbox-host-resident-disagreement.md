---
id: FIR-BUG-wasm-none-unbox-host-resident-disagreement
status: confirmed
classification: wasm-adapter
lean-toolchain: leanprover/lean4:v4.37.1
lean-revision: 6be762c4573d467cf3159beda61a8e74cc269a36
phase: wasm
pass: none
discovered-by: refinement-proof
first-seen: 2026-12-25
reproduction: integration/talos/FirTalos/Binary/LinkerUnbox.lean
regression: none
---

# Summary

The W6 concrete host `readBoxedScalar` / `unboxStep` is strictly more permissive
than both `Spec.unbox` and the W7 emitted `ResidentScalarBox` helpers, returning
values (including wrong-type lanes) on four input classes where the emitted
resident Wasm helpers trap with `"unreachable"`.

## Minimal reproduction

Kernel-checked witnesses for both the concrete host `unboxStep` return outcomes
and the actual emitted `ResidentScalarBox` resident Wasm trap outcomes are
proved in `integration/talos/FirTalos/ResidentUnbox.lean` and
`integration/talos/FirTalos/Binary/LinkerUnbox.lean`:

1. **Out-of-range tagged immediate for `.uint8` (`513`, payload `256`):**
   - `ResidentUnbox.mismatch_witness_uint8_outOfRange`:
     `readBoxedScalar s .uint8 ⟨513, _⟩ = .ok (.uint8 0)` (truncating `256` to `0`).
   - `Linking.unboxUInt8_traps_outOfRange`:
     `unboxStep .uint8 a [.i32 513] = .Return [.i32 0] (clearFailure a)`, whereas
     `Wasm.run` of the adapted `ResidentScalarBox.unboxUInt8Function` returns
     `.Trap b "unreachable"`.
2. **Out-of-range tagged immediate for `.uint16` (`131073`, payload `65536`):**
   - `ResidentUnbox.mismatch_witness_uint16_outOfRange`:
     `readBoxedScalar s .uint16 ⟨131073, _⟩ = .ok (.uint16 0)` (truncating `65536` to `0`).
   - `Linking.unboxUInt16_traps_outOfRange`:
     `unboxStep .uint16 a [.i32 131073] = .Return [.i32 0] (clearFailure a)`, whereas
     `Wasm.run` of the adapted `ResidentScalarBox.unboxUInt16Function` returns
     `.Trap b "unreachable"`.
3. **Stored-kind mismatch on a live `.boxed` heap object (`.uint64` box passed to `unbox .uint32`):**
   - `ResidentUnbox.mismatch_witness_heapKind_ignored`:
     for any live `.uint64` heap box at `a`, `readBoxedScalar s .uint32 a = .ok (.uint64 v)`
     because `readBoxedScalar` ignores its `expected` parameter once `hdr.kind == .boxed`.
   - `Linking.unboxUInt32_traps_heapKind_mismatch`:
     `unboxStep .uint32 stH [.i32 (UInt32.ofNat a.value)] = .Return [.i64 v] (clearFailure stH)`
     (returning a `.i64` value from `unboxFn .uint32` whose declared Wasm result type
     is `[.i32]`!), whereas `Wasm.run` of the adapted
     `ResidentScalarBox.unboxUInt32Function` returns `.Trap b "unreachable"` at the
     `header.aux0 == BoxedScalarKind.uint32.code` check.
4. **Additional domain gaps (heap-boxed `.uint8`/`.uint16` and `< heapBase` addresses):**
   - `readBoxedScalar` accepts a live `.boxed` heap object (or promoted-tag `.natural`)
     for `.uint8` / `.uint16` (whereas `unboxUInt8Function` / `unboxUInt16Function`
     require tag bit `1` and reject heap pointers), and `readLiveHeader` accepts
     8-byte-aligned addresses in `8..65528` (`< heapBase = 65536`, whereas the
     heap-box resident helpers enforce `!(a < heapBase)`).

## Exact commands

```sh
mkdir -p .deps/tmp
export TMPDIR="$PWD/.deps/tmp"
export LAKE_CACHE_DIR="$(bash scripts/fir-lake-cache-path.sh)" LAKE_ARTIFACT_CACHE=true LAKE_RESTORE_ARTIFACTS=true
make talos-setup
cd .deps/talos-434/project
lake build FirTalos.ResidentUnbox FirTalos.Binary.LinkerUnbox
```

## Expected semantics

On any input admitted by `Linking.Operation`, the W6 concrete host helper
`unboxStep kind` and the W7 emitted resident helper `ResidentScalarBox.unbox*Function`
must agree on whether the call succeeds and on the returned Wasm value.

At the source level (`Fir/LeanIR/Spec/Step.lean:195-204`), `Spec.unbox h v ty`
enforces BOTH:
- on `.object (.tagged p _)`: `ensure .fir (ty.boxIsTagged a && p < 256 ^ ty.byteWidth a)`
  (so `p = 256` for `.uint8` and `p = 65536` for `.uint16` fault in `Spec.unbox`), and
- on `.object (.heap l)`: `let .boxed s := (← live h l).object` and
  `ensure .fir (s.type == ty)` (so a `.uint64` box fails `Spec.unbox _ _ .uint32`).

Moreover, `Spec.HeapWF` (`Fir/LeanIR/Spec/HeapWF.lean:62`) requires
`| .boxed v => v.type.boxIsTagged a = false`, so well-formed `.bits32` source heaps
never contain heap-boxed `.uint8` or `.uint16` objects, and hosted allocation
places every live heap object at `≥ heapBase`.

## Actual behavior

`Fir/Wasm/Concrete/Runtime.lean:270` (`readBoxedScalar`) diverges from both
`Spec.unbox` and `Fir/Wasm/Emit/ResidentScalarBox.lean`:
- For `.uint8` and `.uint16` tagged immediates, it truncates `payload` via
  `UInt8.ofNat` / `UInt16.ofNat` without checking `< 256` / `< 65536`.
- For `.uint8` and `.uint16` heap addresses, it falls through to live `.boxed`
  and promoted `.natural` heap objects.
- For any live `.boxed` heap object, it returns `readHeapBoxedScalar` without
  checking `scalar.kind == expected` (allowing `unboxStep .uint32` to return an
  `.i64` lane).
- For any heap box, `readLiveHeader` does not enforce `heapBase ≤ a.value`.

Conversely, the W7 emitted resident helpers in
`Fir/Wasm/Emit/ResidentScalarBox.lean` and `Fir/Wasm/Emit/ResidentFloat.lean`
enforce `payload < 256` / `< 65536`, tag-only `.uint8`/`.uint16`,
`header.aux0 == expected.code`, and `heapBase ≤ a.value`, trapping with
`"unreachable"` on violations.

## Proof or differential evidence

- `integration/talos/FirTalos/ResidentUnbox.lean`:
  - `ResidentUnbox.UnboxValid` characterizes the exact domain on which host and
    resident agree across all 7 `BoxedScalarKind`s (`unbox_runs`).
  - `mismatch_witness_uint8_outOfRange`, `mismatch_witness_uint16_outOfRange`,
    and `mismatch_witness_heapKind_ignored` prove the host succeeds on the
    violating inputs.
- `integration/talos/FirTalos/Binary/LinkerUnbox.lean`:
  - `operation_unbox` proves `Linking.Operation` for all 7 `BoxedScalarKind`s
    conditioned on per-call `UnboxValid` (plus `0 < b.mem.pages` for `.uint16`,
    because `unboxUInt16Function` uses `retypeRaw` to save/store/load/restore
    address `0` in page `0` while leaving linear memory unchanged).
  - `unboxUInt8_traps_outOfRange`, `unboxUInt16_traps_outOfRange`, and
    `unboxUInt32_traps_heapKind_mismatch` prove the concrete host returns while
    the adapted emitted resident Wasm helper traps with `"unreachable"`.

### Companion audit of `.usizeProj` reachability

While proving the companion projection helpers in
`integration/talos/FirTalos/ResidentScalarProj.lean`, we also verified the
status of `RuntimeOp.usizeProj`:
- `Fir/Wasm/Lower.lean:2196` lowers `.uproj index x` to
  `.call (.runtime (.usizeProj index))`.
- `Fir/Wasm/Emit/ResidentRuntime.lean:361` (`readProjectionName?`) handles only
  `.objectProj` and `.scalarProj`, and `Fir/Wasm/Emit/ResidentLinker.lean` has
  no linking step for `.usizeProj`.
- Because `ResidentLinker.Policy.requireNoRuntimeOperations` defaults to `true`
  (`Fir/Wasm/Emit/ResidentLinker.lean:101,557`), any lowered module containing
  `.usizeProj` **fails closed** before producing a closed linked package.
  Thus `.usizeProj` cannot reach a supported closed linked package today.

## Semantic impact

1. **Well-formed `Spec` programs (`Accepted` / `HeapWF`):** Neither an
   out-of-range tagged immediate (`256` / `65536`), nor a heap-boxed
   `.uint8`/`.uint16`, nor a kind-mismatched live `.boxed` object can arise on a
   defined `Spec.unbox` step in a well-formed `Spec` heap (`Spec.unbox` +
   `Spec.HeapWF` imply `UnboxValid`, and hosted heaps place live objects at
   `≥ heapBase`). Therefore, this discrepancy does **not** refute end-to-end
   refinement for well-formed hosted programs, provided the binary linker's
   store relation carries the live-object / `UnboxValid` invariant.
2. **Standalone W6-vs-W7 helper contract (`Linking.Operation`):** Unconditional
   refinement of `unboxStep` by `ResidentScalarBox.unbox*Function` over
   `ResidentMemoryRel` alone is **false**, and `unboxStep .uint32` even violates
   its own `unboxFn .uint32` result type (`[.i32]`) on a live `.uint64` heap box.
   `operation_unbox` therefore keeps `UnboxValid` explicit as a per-call premise
   until either W6 tightens `readBoxedScalar` to match `Spec.unbox` or the
   top-level `HostedView` discharges `UnboxValid` from `HeapRel` + `Spec.unbox`.

## Classification and triage

Confirmed `wasm-adapter` discrepancy between W6 concrete host `readBoxedScalar`
(`Fir/Wasm/Concrete/Runtime.lean:270`) and W7 `ResidentScalarBox`
(`Fir/Wasm/Emit/ResidentScalarBox.lean`). Both `Spec.unbox` and W7 enforce the
strict checks; W6 is the outlier. Note also that `unboxUInt16Function` accesses
scratch word `0` via `retypeRaw` (`0 < b.mem.pages`, automatically satisfied on
any initialized resident memory with `heapBase = 65536`, i.e. `pages ≥ 1`).

## Workaround

`FirTalos.Linking.operation_unbox` isolates the exact valid domain via the
per-call predicate `FirTalos.ResidentUnbox.UnboxValid` (discharged on
well-formed hosted runs by `Spec.unbox` + `Spec.HeapWF` + `HeapRel`) without
weakening any soundness claim or editing W6/W7 during the active migration.

## Upstream tracking

none

## Resolution and regression

unresolved
