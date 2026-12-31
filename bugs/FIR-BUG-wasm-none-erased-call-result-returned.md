---
id: FIR-BUG-wasm-none-erased-call-result-returned
status: confirmed
classification: wasm-adapter
lean-toolchain: leanprover/lean4:v4.37.1
lean-revision: 6be762c4573d467cf3159beda61a8e74cc269a36
phase: wasm
pass: none
discovered-by: adversarial-review
first-seen: 2026-12-31
reproduction: bugs/repro/ErasedCallResult.lean
regression: none
---

# Summary

A function can return the erased result of a direct call at type `tobject`. Lean
emits such code. The source semantics runs it, and the Wasm backend refuses it.

## Minimal reproduction

```lean
def pp (f : Nat → PLift (1 = 1)) : PLift (1 = 1) := f 0
```

Lean 4.37.1 emits this wrapper (seen by fir/fable_claude in
`trace.compiler.ir.result`):

```
def pp._redArg._boxed (x_1 : tagged) : tobj :=
  let x_2 : ◾ := pp._redArg x_1;
  ret x_2
```

The reproduction has the same shape, written by hand.

## Exact commands

```sh
lake env lean bugs/repro/ErasedCallResult.lean
```

## Expected semantics

The call returns the erased value, which is word 0. A `tobject` can hold it.

## Actual behavior

- Source: `Accepted` holds, and the run ends with the erased value.
- Compiler: refuses with `stackMismatch`, `tobject` expected and `erased` found.

## Proof or differential evidence

The reproduction runs both, with a control that returns a tagged value and
compiles.

## Semantic impact

No wrong code. `WasmSupported` is false for the program, so `Covers` does not
promise that it compiles. It is a limit of the backend that real Lean code can
meet. How often it occurs was not measured.

## Classification and triage

Lowering of `return`. `leanCompatible` does not let an erased value flow into
`tobject`.

## Workaround

None.

## Upstream tracking

None.

## Resolution and regression

Open. The lowering could return the constant 0 when the variable is erased and the
result is `tobject`. Then `WasmSupported` can admit the program.
