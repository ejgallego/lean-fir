---
id: FIR-BUG-impure-none-string-decodechar-spec-typed
status: fixed
classification: fir-semantics
lean-toolchain: leanprover/lean4:v4.37.1
lean-revision: 6be762c4573d467cf3159beda61a8e74cc269a36
phase: impure
pass: none
discovered-by: invariant-check
first-seen: 2026-12-30
reproduction: bugs/repro/DecodeCharPosition.lean
regression: Fir/LeanIR/Spec/Tests/Soundness.lean
---

# Summary

`Spec.Request.typed` omits both bounds and UTF-8 boundary validity for
`String.decodeChar`, so live, owned, `Accepted` calls on out-of-bounds or
mid-UTF-8 positions end in `.definedFail` (`externalRefusal`) in `Spec` while
the compiled Wasm binary either traps (`.goesWrong`) or returns a bogus byte
(`.terminates`).

## Minimal reproduction

A two-declaration `Accepted` and `Format`-valid program:

```text
extern String.decodeChar (s : @& object) (i : @& tobject) (h : erased) : UInt32
def repro_decodeChar (s : @& object) (i : @& tobject) : UInt32 :=
  let r := String.decodeChar s i erased
  return r
```

Tested inputs (all live, `rc = 1`, `HeapForm` and `LiveArgs` valid, zero memory
pressure):

1. Control: `s = "a"`, `i = 0` → `Spec` terminates with `97`, Wasm returns `97`.
2. Control: `s = "é"`, `i = 0` → `Spec` terminates with `233`, Wasm returns `233`.
3. Out-of-bounds: `s = "a"`, `i = 1` (or `s = ""`, `i = 0`).
4. In-bounds mid-UTF-8: `s = "é"` (`[0xc3, 0xa9]`), `i = 1` (`1 < 2 = s.utf8ByteSize`).

## Exact commands

Verified on `main @ 9783432ed` / `phase2/compiler-statement @ 173cd3638`
(reproducer scripts preserved in `.worktrees/agy-val/.deps/validation/falsify-ceg/`):

```sh
export LAKE_CACHE_DIR="$(bash scripts/fir-lake-cache-path.sh)"
export LAKE_ARTIFACT_CACHE=true LAKE_RESTORE_ARTIFACTS=true
taskset -c 0 lake -d .deps/talos-434/project env lean --run \
  .deps/validation/falsify-ceg/ReproDecodeChar.lean \
  .deps/validation/falsify-ceg/repro_decodeChar.wasm
node .deps/validation/falsify-ceg/repro_decode_char.mjs \
  .deps/validation/falsify-ceg/repro_decodeChar.wasm
```

## Expected semantics

In Lean, `String.decodeChar` carries an erased proof `(s.toByteArray.utf8DecodeChar? i).isSome = true`.
Under FIR's erased-proof contract (`Fir/LeanIR/Spec/Model.lean`), any call
whose runtime arguments violate the erased proof must fail `Spec.Request.typed`
so `Spec` goes wrong (`.goesWrong`) before consulting the external oracle.

## Actual behavior

* `Fir/LeanIR/Spec/Model.lean:264` gives `String.decodeChar`
  `argTypes = some [.string, .nat, .any]`, and `provedIndex` (lines 282–286)
  omits `String.decodeChar` entirely and has no UTF-8 boundary validity check.
* Therefore `req.typed heap = true` for both `("a", 1)` and `("é", 1)`.
* `Fir/Compiler/PrimitiveTable.lean:330-331` evaluates
  `if h : (s.toByteArray.utf8DecodeChar? i).isSome = true then some (s.decodeChar i h) else none`,
  returning `none` → `.refuse "unsupported arguments"` → `Spec` ends in
  `.definedFail #[] 0 (.externalRefusal ``String.decodeChar "unsupported arguments")`.
* Compiled Wasm (`Fir/Wasm/Emit/ResidentString.lean:1945`, `decodeCharFunction`,
  compiled via `typedBinaryBackend`, 2,559 bytes, 0 imports):
  * `("a", 1)` (and `("", 0)`): **traps (`unreachable` → `.goesWrong`)**;
  * `("é", 1)`: `utf8WidthName` treats continuation byte `0xa9` as width 1 and
    **returns `169` (`.terminates`)**.

## Proof or differential evidence

* `Spec.checkModule .bits32 = true`, `initOrder = []`, `Unrefined.unrefined = true`,
  `keepsResults = true`, `Spec.RC.certifyClosures true = ok`.
* `Refines` between `.goesWrong` / `.terminates 169` and `.definedFail` is `False`,
  refuting both `CompilerStatement.Statement` (`173cd3638`) and `Contract.Correct`
  for any target/primitives table containing `String.decodeChar`.
* `integration/talos/FirTalos/Binary/JointByteArraySizeAndReads.lean:19-23`
  already notes that `Served` fails for `String.decodeChar` for this reason, so
  `String.decodeChar` is not in `All.entry` on `main` (Theorem B on `main` is
  unaffected).

## Semantic impact

Affects `CompilerStatement.Statement` and `Contract.Correct` for `callPrimitives`
(which includes `String.decodeChar`). Note that adding `String.decodeChar` to
`provedIndex`/`inRange` alone is insufficient because `("é", 1)` satisfies
`1 < s.utf8ByteSize`; `Spec.Request.typed` needs the exact UTF-8 validity
predicate `(s.toByteArray.utf8DecodeChar? i).isSome`.

## Classification and triage

Confirmed `fir-semantics` defect in `Fir/LeanIR/Spec/Model.lean` (`Request.typed`).
An exhaustive 149-primitive sweep (`86,215` requests, `11,358` `typed = true`)
across `callPrimitives` and all 7 `ArrayWrites` found:

* `0` other `typed = true → .refuse` gaps among the other 144 primitives in `callPrimitives`;
* the 4 non-routed `ArrayWrites` (`Array.pop`, `Array.uset`, `Array.set`, `Array.swap`)
  currently have `Spec.argTypes = none` and `provedIndex = false` and exhibit the
  same `typed = true → .refuse` vs. Wasm return/trap mismatch until their
  `argTypes` and bounds checks (including two-index bounds for `Array.swap`) are
  added to `Spec.Request.typed`.

## Workaround

None (excluding `String.decodeChar` from `All.entry` only avoids it in Theorem B,
not in `callPrimitives`).

## Upstream tracking

None.

## Resolution and regression

Fixed. `Spec.Request.typed` in `Fir/LeanIR/Spec/PrimitiveTypes.lean` asks that a
character starts at the position (`decodes`). `Spec/Tests/Soundness.lean` checks it.
`bugs/repro/DecodeCharPosition.lean` and `.mjs` run the inputs of this card:

| Input | Source | Binary |
| --- | --- | --- |
| `"a"` at 0 | returns 97 | returns 97 |
| `"é"` at 0 | returns 233 | returns 233 |
| `"a"` at 1 | goes wrong | traps |
| `""` at 0 | goes wrong | traps |
| `"é"` at 1 | goes wrong | returns 169 |

The theorem promises nothing about a source run that goes wrong.
`String.decodeChar` still has no entry in the table of the Talos proof.
