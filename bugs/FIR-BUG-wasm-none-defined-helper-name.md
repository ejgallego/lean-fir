---
id: FIR-BUG-wasm-none-defined-helper-name
status: confirmed
classification: fir-semantics
lean-toolchain: leanprover/lean4:v4.37.1
lean-revision: 78f3e2cfc3289d521a7a045739d9f4d0eea95dca
phase: wasm
pass: none
discovered-by: refinement-proof
first-seen: 2026-12-25
reproduction: bugs/repro/DefinedHelperName.lean
regression: bugs/repro/DefinedHelperName.lean
---

# Summary

The linker redirects calls of a function that the program defines, if the function has the
name of a resident external. The compiled program then runs the helper and not the definition.

## Minimal reproduction

A program defines `Int.decEq x y := 7`, imports `Nat.sub`, and calls both.

## Exact commands

From the repository root, after `lake build Fir`:

```sh
lake env lean bugs/repro/DefinedHelperName.lean
```

## Expected semantics

`Correct` in `Fir/Compiler/Contract.lean` speaks about every accepted program. The source
runs the definition that the program contains.

## Actual behavior

For `Int.decEq` the linked `f` calls `fir_big_ext_Int_decEq`. For `Nat.decEq`, `Nat.decLt`,
`UInt32.decEq` and `UInt8.ofNat` the compiler refuses a supported program.

## Proof or differential evidence

Found in the proof that the linker keeps calls of the program's own functions. The rewrites
of `ResidentNumeric`, `ResidentBigNumeric`, `ResidentNatArithmetic` and `ResidentNatShift`
go by name. They do not ask if the module imports the name. The plan in
`applyPersistentPlan` also offers them the names of all defined functions.
`ResidentFixedWidth.internalizeAvailable` selects defined functions on purpose, see
`FIR-BUG-wasm-none-fixed-width-source-definition-frontier`.

## Semantic impact

Wrong code for accepted programs, so `Correct` is false for the binary backend. `Covers` is
false too. Output of Lean's own library is not affected as far as we know: there the
definition and the helper compute the same value.

## Classification and triage

A name does not determine a definition. Proposed repair: the plan replaces only imports. A
separate early pass turns a definition into an import if its code is the known library code.
This keeps the fast `UInt32.ofNat`, and it has a proof of its own.

## Workaround

None.

## Upstream tracking

None.

## Resolution and regression

Open. The reproduction records the present behavior.
