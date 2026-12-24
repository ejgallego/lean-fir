---
id: FIR-BUG-wasm-none-bits32-number-representation
status: fixed
classification: compiler
lean-toolchain: leanprover/lean4:v4.37.0-rc2
lean-revision: 97c12b4b3a30da846df0acb6ea9bedffa21428ea
phase: wasm
pass: none
discovered-by: proof
first-seen: 2026-12-24
reproduction: Fir/Wasm/Emit/ResidentNumeric.lean
regression: integration/talos/artifact/resident-big-numeric-client.mjs
---

# Summary

The resident numeric and boxing helpers used the earlier 64-bit tagging rules,
with promoted tags. The source model uses the 32-bit rules of `lean.h`. The two
disagreed on `Int`, `Nat` and boxed `UInt32` values.

## Minimal reproduction

```lean
def negI (i : Int) : Int := Int.neg i
def ofN (n : Nat) : Int := Int.ofNat n
def succN (n : Nat) : Nat := n + 1
def boxU (x : UInt32) : Option UInt32 := some x
```

## Exact commands

In a Lean file that imports `Fir.Compiler.Contract` and `Fir.Compiler.LCNF`,
capture each function with `Lcnf.compileEntry`, compile it with
`Contract.compileBinary`, and write the bytes to a file. Instantiate the module
in Node with no imports, call the export, and read the result word and header.

## Expected semantics

`Fir/LeanIR/Arch.lean` at `bits32`, and `ObjectWF` in
`Fir/LeanIR/Spec/HeapWF.lean`:

- `Int` in `[-2^30, 2^30)`: immediate, two's complement in 31 bits. Otherwise
  an integer object.
- `Nat` up to `2^31 - 1`: immediate. Otherwise a counted natural object.
- Boxed `UInt32`: always a counted boxed object.

## Actual behavior

Before the fix:

| Value | Source model | Binary |
| --- | --- | --- |
| `Int` -1 | immediate, payload `2^31 - 1` | persistent natural, marker 1 |
| `Int` `2^30` | integer object | immediate, payload `2^30` |
| `Nat` `2^31` | counted natural, marker 2 | persistent natural, marker 1 |
| boxed `UInt32` 5 | boxed object | immediate, payload 5 |
| boxed `UInt32` `2^31` | boxed object | persistent natural, marker 1 |

## Proof or differential evidence

`negI` on the word `0xffffffff`, which the model decodes as -1, returns
-2147483647 instead of 1.

A weaker heap relation does not help. The immediate word with payload `2^30`
is the integer `2^30` in the binary and `-2^30` in the model.

## Semantic impact

The laws that relate primitives and heap objects to the binary are false for
these values, so the Tier 1 theorem could not be proved for programs that use
them. A host that follows the 32-bit rules got wrong `Int` results.

## Classification and triage

Generator (W7). The wrong words came from `ResidentNumeric`,
`ResidentBigNumeric`, `ResidentLiteral` and `ResidentScalarBox`. Hosts and
clients that build or read these words had the same rules.

## Workaround

none

## Upstream tracking

none

## Resolution and regression

The helpers now build and accept only the 32-bit representations. The older
runtime model (`maxTaggedPayload`, `box` and `unbox` in
`Fir/LeanIR/Runtime/Execution.lean`), the concrete runtime and the JavaScript
hosts use the same limits.

`checkBits32Boundaries` in `resident-big-numeric-client.mjs` runs every `Int`
and `Nat` operation over the values next to 0, `2^30`, `2^31`, `2^32`, `2^63`
and `2^64`. It checks the result and its exact word or header, and that objects
holding an immediate value are rejected. `resident-scalar-box-client.mjs` does
the same for boxed `UInt32`.

No helper builds a natural with the promoted marker any more. The tests for that
marker in `ResidentRelease`, `ResidentReferenceCount` and `ResidentRuntime` are
unreachable and can be removed with their proofs.
