---
id: FIR-BUG-wasm-none-resident-string-dependencies
status: fixed
classification: compiler
lean-toolchain: leanprover/lean4:v4.37.0-rc2
lean-revision: 97c12b4b3a30da846df0acb6ea9bedffa21428ea
phase: wasm
pass: none
discovered-by: invariant-check
first-seen: 2026-12-24
reproduction: Fir/Compiler/InventoryProbes.lean
regression: Fir/Compiler/InventoryProbes.lean
---

# Summary

`compileBinary` rejected a program whose only String or Name primitive is
`String.hash` or `Lean.Name.beq`, although the binary backend supports both.

## Minimal reproduction

```lean
def hashOf (s : String) : UInt64 := s.hash
def sameName (a b : Lean.Name) : Bool := a.beq b
```

## Exact commands

```sh
lake build Fir.Compiler.InventoryProbes
```

## Expected semantics

Both programs satisfy `Supported` of the binary backend, so `Covers` promises a
module.

## Actual behavior

At `ad7d29a48` linking stops with `missingStringHelper fir_string_validate` for
`hashOf` and `missingHelper fir_ext_String_decEq` for `sameName`. Both compile
if the program also uses `String.decEq`.

## Proof or differential evidence

One caller for each of the 169 supported declarations was compiled at the
signature that Lean's pipeline assigns. These two failed. Seven declarations
belong to client libraries and have no signature in core Lean. The other 160
compiled.

## Semantic impact

The compiler stops with an error. No wrong module was produced. The coverage
half of the final goal is false for such programs.

## Classification and triage

Linker (W7). The String step installs its helpers only if the program imports a
String operation. The hash and Name helpers also call String helpers, and only
checked that they were present.

## Workaround

Use a String comparison in the same program.

## Upstream tracking

none

## Resolution and regression

`ResidentString.ensureHelpers` installs the String helpers that a module does
not have yet. The hash and Name families call it for the helpers in their own
bodies. A module that already has them is unchanged.

`InventoryProbes` compiles one call to every supported declaration, at the
signature from Lean's pipeline, and the two programs above.
