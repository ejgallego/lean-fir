---
id: FIR-BUG-wasm-none-rc1-append-specialization
status: fixed
classification: upstream-drift
lean-toolchain: leanprover/lean4:v4.37.0-rc1
lean-revision: 0b77e12952ad39077d80d8bd6b66d601f225c321
phase: wasm
pass: none
discovered-by: invariant-check
first-seen: 2026-12-01
reproduction: Fir/Wasm/Emit/SourceExamples.lean
regression: Fir/Wasm/Emit/SourceExamples.lean
---

# Summary

RC1 source capture failed to recompile an imported specialization used by
`Array.appendList` after moving selective origin eviction to the two RC1 tries.

## Minimal reproduction

Build the existing `SourceArrayAppendFixture.appendNestedArrays` regression.
It captures the real imported `Array.appendList` closure, then requires its
generated `List.foldl` specialization to stop being a declaration import.

## Exact commands

Use the repository's RC1 toolchain and the normal Lake cache policy, then run
`lake build Fir.Wasm.Emit.SourceExamples` at repository root.

## Expected semantics

Capture and internalization find a real body for the specialization, without
invalidating unrelated imported declarations or requiring a host extern.

## Actual behavior

At `09dc0fecf771427b39bd4d3366321c36443cab88`, individual-root compilation
of `Array.appendList` for the non-deferred input failed with
`Unknown constant List.foldl._at_.Array.appendList.spec_0._redArg`.

## Proof or differential evidence

`lake build Fir.Wasm.Emit.SourceExamples` passed at integration base
`957307ab69f0d10e5e4856801764ae6c1ce9685e`. The strengthened
`appendNestedArrays` regression requires the specialization to have a captured
code body and to be absent from the external declarations.

## Semantic impact

Compilation stops before execution. No wrong Wasm result has been observed.

## Classification and triage

RC1 loads imported helper names from the IR part when it is available. The
olean reverse index alone omitted helpers such as `Array.appendList._redArg`
from origin eviction. The synthetic compilation also needs the original
specialization arguments for each imported generic root whose origin is reset.

## Workaround

None. The source regression remains strict.

## Upstream tracking

None.

## Resolution and regression

`d6bd2dd3df7c17954d595a9c3bdb3e38eed1f3ea` includes the selected modules' IR
rows in origin eviction and restores specialization arguments before
recompilation. The same commit strengthens the cross-module regression.

For the related RC1 artifact gate, `bf13a8a2a7f7488b2c5b0346f2d83a7ac13746a4`
links `getObjTagNat` in the resident runtime and adds its import-free Lean-oracle
differential. `06922baa643c9a095d1a8d045b1e1f562c15e3d4` pins the extra
pre-link declaration import in `SourceExamples`.

The [source Format fixture](../integration/talos/artifact/FirWasmSourceExample.lean)
pins the ordered dispatch inventory. The 43 old rows match exactly after
removing RC1 row 28, `getObjTagNat`, between `Nat.add` and `Nat.decEq`. Its two
closure matches have arity 2 and fixed counts 1 and 0. The artifact test hosts
provide the borrowed tag read for pre-link rendering. Both exhaustive Format
fixtures exercise the production scalar-box linker for the additional tagged
`UInt8` box and require zero final imports. The
[artifact gate](../integration/talos/artifact/check.sh) checks the binary imports
and concrete Node and browser rendering.
