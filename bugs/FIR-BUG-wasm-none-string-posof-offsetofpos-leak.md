---
id: FIR-BUG-wasm-none-string-posof-offsetofpos-leak
status: fixed
classification: compiler
lean-toolchain: leanprover/lean4:v4.37.1
lean-revision: 6be762c4573d467cf3159beda61a8e74cc269a36
phase: wasm
pass: none
discovered-by: invariant-check
first-seen: 2026-12-27
reproduction: bugs/repro/StringPosOfOffsetOfPosLeak.lean
regression: bugs/repro/StringPosOfOffsetOfPosLeak.lean
---

# Summary

`ResidentString.posOfFunction` (`String.Internal.posOf`) and
`ResidentString.offsetOfPosFunction` (`String.Internal.offsetOfPos`) never
decrement their owned parameters (`sourceParam`, and `positionParam` in
`offsetOfPos`), leaking owned heap objects on every call.

## Minimal reproduction

Inspect `Fir.Wasm.Emit.ResidentString.posOfFunction.body` and
`offsetOfPosFunction.body` against the Lean 4.37.1 LCNF signatures
(`def String.Internal.posOf s c : tobj := extern` and
`def String.Internal.offsetOfPos s pos : tobj := extern`, both with owned
parameters).

## Exact commands

```sh
lake build Fir
lake env lean bugs/repro/StringPosOfOffsetOfPosLeak.lean
```

## Expected semantics

Owned parameters must be decremented via `ResidentRelease.checkedDecrementLocal`
before returning, so caller-owned strings (and heap `Nat` positions) are freed
or return to `rc == 1` for subsequent in-place reuse.

## Actual behavior

`Fir/Wasm/Emit/ResidentString.lean:1216-1277` neither calls
`ResidentRelease.decrementOnceName` nor `ResidentRelease.checkedDecrementLocal`
in `posOfFunction` or `offsetOfPosFunction`. In `Std.Format.prettyM`
(`source-pretty-format.wasm.lcnf:384-385, 1412-1416`), callers emit `inc` before
`String.Internal.posOf`, permanently bumping string refcounts to `≥ 2` and
disabling in-place reuse.

## Proof or differential evidence

`bugs/repro/StringPosOfOffsetOfPosLeak.lean` verifies that neither
`ResidentString.posOfFunction.body` nor `ResidentString.offsetOfPosFunction.body`
contains any call to `ResidentRelease.decrementOnceName` or runtime `.dec`.

## Semantic impact

Leaks owned strings/positions in real programs (including `Std.Format.prettyM`),
disables exclusive string reuse, and breaks RC preservation / `Frugal` under
`CompilerV2Goal`.

## Classification and triage

W7 emitter bug in `Fir/Wasm/Emit/ResidentString.lean` (`posOfFunction`,
`offsetOfPosFunction`).

## Workaround

none

## Upstream tracking

none

## Resolution and regression

Fixed in `Fir/Wasm/Emit/ResidentString.lean`: `posOfFunction` decrements
owned `sourceParam` and `offsetOfPosFunction` decrements both owned
`sourceParam` and owned `positionParam` via
`ResidentRelease.checkedDecrementLocal` before returning (`checkPrerequisites`
already enforces `ResidentRelease.decrementOnceName`). Regressed in
`bugs/repro/StringPosOfOffsetOfPosLeak.lean` and
`integration/talos/artifact/resident-string-client.mjs`.
