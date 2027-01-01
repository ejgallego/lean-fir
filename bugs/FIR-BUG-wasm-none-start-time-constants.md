---
id: FIR-BUG-wasm-none-start-time-constants
status: confirmed
classification: compiler
lean-toolchain: leanprover/lean4:v4.37.1
lean-revision: 6be762c4573d467cf3159beda61a8e74cc269a36
phase: wasm
pass: none
discovered-by: differential-test
first-seen: 2027-01-01
reproduction: bugs/repro/StartTimeConstant.lean
regression: none
---

# Summary

Lean evaluates ordinary top-level constants when the program starts. The FIR binary evaluates each
of them at its first use, or never.

## Minimal reproduction

```lean
def table : Nat := panicCore "bad table"
def f (x : UInt32) : Nat := if x == 0 then table else 7
```

## Exact commands

```sh
lake build Fir.Compiler.Contract Fir.Wasm.Emit.Source
lake env lean bugs/repro/StartTimeConstant.lean
node bugs/repro/start-time-constant.mjs
```

For native Lean, add a `main` that prints `main starts` and then `f 5`, and compile it with
`lean -c` and `leanc`.

## Expected semantics

`EmitC` initializes every constant that is neither a closed term (`_closed_N`) nor simple ground
data when the module is initialized, before `main`. `Spec.start` does the same: it runs
`Module.initOrder` before the entry. Native output:

```text
bad table
main starts
f 5 = 7
```

## Actual behavior

```text
instantiated, reports []
f 5 = 7, reports []
f 0 = 0, reports ["bad table"]
f 0 = 0, reports []
```

## Proof or differential evidence

The native run and the Wasm run above have different reports for the call `f 5`.

## Semantic impact

- A report at the start is late or missing. A constant that does not finish stops Lean at the start,
  but not the binary (read, not tested).
- The correctness theorem does not cover these programs: both ownership checks require
  `initOrder = []`, and so does the Delta A+B draft. In a scratch sweep this was the only part of the
  draft domain that refused the three lean-zip entries (1, 15 and 42 constants) and the con-leche demo (544).

## Classification and triage

A defect of the compiler. `compileBinaryArtifact` receives only the program, not the declaration
metadata, so it cannot tell which constants belong to the start.

The repair must keep `_closed_N` constants lazy. Evaluating them at the start is also wrong, see
`FIR-BUG-wasm-none-persistent-cache-eager-panic.md`.

`@[init]` and `initialize` declarations also run at the start and can do I/O. They are not part of
this reproduction.

## Workaround

None. The domain of the theorem excludes these programs.

## Upstream tracking

None. Lean behaves as intended.

## Resolution and regression

Unresolved.
