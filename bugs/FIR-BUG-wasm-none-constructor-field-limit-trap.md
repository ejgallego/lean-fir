---
id: FIR-BUG-wasm-none-constructor-field-limit-trap
status: fixed
classification: wasm-adapter
lean-toolchain: leanprover/lean4:v4.37.1
lean-revision: 6be762c4573d467cf3159beda61a8e74cc269a36
phase: wasm
pass: none
discovered-by: proof
first-seen: 2026-12-24
reproduction: bugs/repro/WideConstructor.lean
regression: integration/talos/artifact/resident-release-client.mjs
---

# Summary

FIR accepts programs with constructors of up to 255 object fields. The emitted
helpers that release a constructor or mark it permanent executed `unreachable`
when it had more than 32. A valid program then trapped where native Lean returns.

## Minimal reproduction

A structure with 33 `Nat` fields, built by a `@[noinline]` function, read, and
dropped. The same program with 32 fields works.

## Exact commands

```sh
WIDE_WASM=.deps/wide.wasm lake env lean --run bugs/repro/WideConstructor.lean
node -e 'WebAssembly.instantiate(require("fs").readFileSync(".deps/wide.wasm")).then(({instance:{exports:x}})=>{console.log(x.drop32(5));console.log(x.drop33(5))})'
```

## Expected semantics

`drop32(5) = 36` and `drop33(5) = 37`, as native Lean prints. If a program is outside
the supported domain, the compiler should refuse it.

## Actual behavior

The module is built with no import and no error. `drop32(5)` returns 36, and
`drop33(5)` stops with `RuntimeError: unreachable`.

## Proof or differential evidence

The program above. Also, in the `resident-cache` fixture, publishing a constructor
returns with 32 fields and traps with 33. `HeapRel.dec` and `HeapRel.persist` have
no field limit, so the emitted helpers do not implement them.

## Semantic impact

A trap in a terminating program. The top-level theorem allows refusal, or an
exhausted resource, but not this.

## Classification and triage

`constructorFieldLimit` in `ResidentRelease.lean` and `ResidentCache.lean` is a
documented generation boundary from the time of the `prettyM` milestone. Nothing
checks it at compile time: `CtorInfo` admission uses `maxObjectFields = 255`.
`resident-cache-client.mjs` expects the trap.

## Workaround

Keep constructors at 32 object fields or fewer.

## Upstream tracking

none

## Resolution and regression

Both helpers now visit the fields in a loop. Release uses the loop that arrays
already had, so its proof covers constructors, and the theorems about
`fir_dec_once` no longer assume at most 32 fields. `resident-release-client.mjs` and
`resident-cache-client.mjs` check constructors with 33 and 255 fields.
