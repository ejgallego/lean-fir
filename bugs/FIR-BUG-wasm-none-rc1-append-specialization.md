---
id: FIR-BUG-wasm-none-rc1-append-specialization
status: candidate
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

RC1 source capture fails to recompile an imported specialization used by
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

The fallback for the non-deferred input fails in individual-root compilation
of `Array.appendList`: `Unknown constant List.foldl._at_.Array.appendList.spec_0._redArg`.

## Proof or differential evidence

The failure is at the existing source regression. The new trie and selective
reset controls independently preserve checked bodies, survivor origin IDs,
and the original warmed environment. This does not yet isolate the later
lookup that fails to regenerate the specialization.

## Semantic impact

Compilation stops before execution. No wrong Wasm result has been observed.

## Classification and triage

The RC1 caller-owned specialization boundary needs a separate diagnosis.
The distinct Format import inventory drift in the same suite is not explained
by this failure.

## Workaround

None. The source regression remains strict.

## Upstream tracking

None.

## Resolution and regression

Pending. Retain the existing cross-module regression at full strength.
