---
id: FIR-BUG-wasm-none-list-consume-retain-before-release
status: fixed
classification: compiler
lean-toolchain: leanprover/lean4:v4.37.1
lean-revision: 67e90cfa6
phase: wasm
pass: none
discovered-by: proof
first-seen: 2027-01-01
reproduction: integration/talos/artifact/resident-array-client.mjs
regression: integration/talos/artifact/resident-string-client.mjs
---

# Summary

Three resident helpers that consume their input took a new reference to each
part they kept, and only then released the input. When the input had a single
owner, the count of that part went up by one and down again. If it was exactly
at the maximum (`maxExactRC`, `2^31 - 1`), the increment froze it for good, so
the object was never freed.

| Helper | What it retained |
| --- | --- |
| `String.ofList` | the tail of every List node |
| `Array.mk` | the tail and the element of every List node |
| `Array.toList` | every element of the Array |

## Minimal reproduction

1. Build a unique `List.cons` node whose tail has the count `0x7fffffff`.
2. Pass it to `fir_ext_String_ofList` or `fir_ext_Array_mk`.
3. Read the count of the tail. It is `0x80000000` (frozen).

For `Array.toList`, use a unique Array with an element at that count.

## Exact commands

```sh
lake build Fir.Wasm.Emit.ResidentArray Fir.Wasm.Emit.ResidentString
bash integration/talos/artifact/check.sh
lake -d .deps/talos-434/project build FirTalos.Binary.LinkerStringWrite
```

## Expected semantics

Consuming an input with a single owner moves its parts, so their counts do not
change. Consuming a shared List takes one reference from its first shared node
and nothing from the nodes behind it: the tail above ends at `0x7ffffffe`.

## Actual behavior

The tail, or the element, ends at the frozen count `0x80000000`.

## Proof or differential evidence

Found by Fable while designing the proof of the releasing loop of
`String.ofList` (`OfListSaturation.lean`, a local experiment). The new engine
tests fail on the old code for each of the three helpers.

## Semantic impact

A memory leak, with no wrong result and no trap. It needs `2^31 - 1`
references to one object, which the source semantics allows.

## Classification and triage

Wasm emitter bug in `Fir/Wasm/Emit/ResidentString.lean` and
`Fir/Wasm/Emit/ResidentArray.lean`. The other callers of `fir_inc_once` in
`Fir/Wasm/Emit` were read, not tested. The Array helpers retain only for a
shared input, or to return or store a reference that is really new.

One related case is not repaired here: `powGeneric` in
`Fir/Wasm/Emit/ResidentNatArithmetic.lean` takes a temporary reference to its
borrowed base, so a heap Nat base exactly at the maximum would be frozen too.

## Workaround

none

## Upstream tracking

none

## Resolution and regression

The helpers now test whether they own the input alone. If so, they overwrite
the moved fields with the immediate `1` (for an Array, they set its size to
zero) and then release it, which frees only that block. At the first shared
List node they release one reference and read the rest as borrowed, retaining
only the elements that `Array.mk` stores.

Engine tests in `resident-string-client.mjs` and `resident-array-client.mjs`
check the exact counts at `0x7fffffff`, and that everything is freed after the
last release. `#guard`s check that `String.ofList` retains nothing, that
`Array.mk` never retains a tail, and that `Array.toList` retains only the
elements of a shared Array.

The linker still installs `fir_inc_once` for `String.ofList`, which no longer
calls it.
