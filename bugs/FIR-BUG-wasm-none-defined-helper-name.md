---
id: FIR-BUG-wasm-none-defined-helper-name
status: fixed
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

This was the behavior before the repair. For `Int.decEq` the linked `f` called `fir_big_ext_Int_decEq`. For `Nat.decEq`, `Nat.decLt`,
`UInt32.decEq` and `UInt8.ofNat` the compiler refused a supported program.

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

A name does not determine a definition. The plan and the steps replace only imports now.
The capture keeps the names of the helper families as externals, so the fast forms of
fixed-width operations stay in use. If a program supplies such a definition itself, it is
compiled like any other function.

## Workaround

None.

## Upstream tracking

None.

## Resolution and regression

Fixed in the commit that adds this text. `applyPersistentPlan` offers the names of imports
that the module does not define, and the helper families rewrite calls of imports only. The
reproduction checks six names: each program calls its own definition. `planTargets_defined`
in `FirTalos/Binary/LinkerPlan.lean` states the property for every module, and
`FirTalos/Binary/LinkerFinal.lean` carries it to the linked module (`Placed.stays`).

Eleven compiled Lean functions have the same bytes before and after the change. In a
capture of the lean-zip compressor, none of 610 definitions has such a name.
