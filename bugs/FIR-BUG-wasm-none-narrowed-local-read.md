---
id: FIR-BUG-wasm-none-narrowed-local-read
status: confirmed
classification: fir-semantics
lean-toolchain: leanprover/lean4:v4.37.1
lean-revision: 78f3e2cfc3289d521a7a045739d9f4d0eea95dca
phase: wasm
pass: none
discovered-by: refinement-proof
first-seen: 2026-12-25
reproduction: bugs/repro/NarrowedLocalRead.lean
regression: bugs/repro/NarrowedLocalRead.lean
---

# Summary

An accepted and supported program does not compile to bytes. The linker narrows
the kind of a local, and then finds its own module invalid. No wrong code is produced.

## Minimal reproduction

`f x := let s := 9 - x`, and then a jump with `s` to a join point that releases it in
the false arm of a flag. The literal 9 has the type `tagged`.

## Exact commands

From the repository root, after `lake build Fir`:

```sh
lake env lean bugs/repro/NarrowedLocalRead.lean
```

## Expected semantics

`Covers` in `Fir/Compiler/Contract.lean`: the compiler accepts every supported
program.

## Actual behavior

`resident call-result refinement produced an invalid module: invalidLocalRefinement`.

## Proof or differential evidence

The jump reads `s` with `localGetObject`, because the join parameter has the kind
`object`. The validator allows this instruction only for a local of kind `tobject`.
`refineFunctionLocals` in `Fir/Wasm/Emit/ResidentCallSite.lean` narrows `s` to
`tagged`, since `Nat.sub` with a small left operand gives a small number. With a
literal of type `tobject` there is no narrowing, and the program compiles.

## Semantic impact

None on compiled programs. `Covers` is false for the binary backend.

## Classification and triage

A small repair is to keep the kind of a local that is read by `localGetObject`.
The same join parameters cause `FIR-BUG-wasm-none-untied-join-decrement`.

## Workaround

None.

## Upstream tracking

None.

## Resolution and regression

Open. After the repair, the first line of the expected output ends with `compiles`.
