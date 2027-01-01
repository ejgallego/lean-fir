---
id: FIR-BUG-wasm-none-string-contains-owned-leak
status: fixed
classification: compiler
lean-toolchain: leanprover/lean4:v4.37.1
lean-revision: 449585dd57a67b48e47c75fb38f4572f4e167b26
phase: wasm
pass: none
discovered-by: proof
first-seen: 2027-01-01
reproduction: integration/talos/artifact/resident-string-client.mjs
regression: integration/talos/artifact/resident-string-client.mjs
---

# Summary

`ResidentString.containsFunction` (`String.Internal.contains`) never decremented
its owned `String` parameter `sourceParam`, leaking every exclusive `String`
passed to `String.Internal.contains` and permanently pinning shared strings'
reference counts.

Related prior card: `FIR-BUG-wasm-none-string-posof-offsetofpos-leak`.

## Minimal reproduction

1. In Lean 4.37.1 (`Init/Data/String/Bootstrap.lean`, `Search.lean`),
   `LCNF.getImpureSignature? ``String.Internal.contains` has signature
   `params = [(s, (obj, false)), (c, (UInt32, false))], ret = UInt8` — `s` is
   owned (`borrow = false`), matching `String.Internal.posOf`.
2. Call `fir_ext_String_Internal_contains(s, 0x03bb)` on an exclusive
   (`rc = 1`) resident `String`.
3. Inspect the header of `s` after return: `s` remains `live = true, rc = 1`
   instead of being released (`live = false`).

## Exact commands

```sh
lake build Fir.Wasm.Emit.ResidentString
bash integration/talos/artifact/check.sh
lake -d .deps/talos-434/project build FirTalos.Binary.LinkerStringWrite
```

## Expected semantics

`String.Internal.contains` owns `sourceParam` and must decrement it via
`ResidentRelease.checkedDecrementLocal` before returning the `UInt8` result,
freeing exclusive strings, decrementing shared strings by 1, and leaving
persistent strings untouched.

## Actual behavior

Before the fix, `ResidentString.containsFunction` returned directly after
comparing `findCodePoint < sourceLength` without calling
`ResidentRelease.decrementOnceName`, leaking the owned `String` argument on
every call.

## Proof or differential evidence

Discovered during `String.Internal.contains` proof verification against Lean
4.37.1's Impure LCNF ownership signature (`borrow = false` on param 0), and
confirmed directly via `LCNF.getImpureSignature? ``String.Internal.contains`.

## Semantic impact

Leaks owned `String` objects on every call to `String.Internal.contains`,
prevents exclusive reuse of shared strings, and violates RC/heap refinement in
`CompilerV2Goal`.

## Classification and triage

Wasm emitter ownership bug in `Fir/Wasm/Emit/ResidentString.lean`
(`containsFunction`).

## Workaround

none

## Upstream tracking

none

## Resolution and regression

Fixed in `Fir/Wasm/Emit/ResidentString.lean`: `containsFunction` saves the
boolean comparison result in `rawLocal`, converts `sourceParam` to
`inputTobjectLocal`, releases it with
`ResidentRelease.checkedDecrementLocal inputTobjectLocal` (already guaranteed
by `checkPrerequisites`), and returns the `UInt8` result. Updated
`LinkerStringWrite.contains_runs` and `stringWrite_settled` to prove the
release step. Regressed with a `#guard` in `Fir/Wasm/Emit/ResidentString.lean`
and exclusive/shared/persistent V8 ownership checks in
`integration/talos/artifact/resident-string-client.mjs`.
