---
id: FIR-BUG-wasm-none-mixed-heap-decoding
status: fixed
classification: fir-semantics
lean-toolchain: leanprover/lean4:v4.37.0-rc2
lean-revision: 97c12b4b3a30da846df0acb6ea9bedffa21428ea
phase: wasm
pass: none
discovered-by: proof
first-seen: 2026-12-24
reproduction: Fir/Wasm/Concrete/SpecHeap.lean
regression: Fir/Wasm/Concrete/SpecHeapRead.lean
---

# Summary

At `c49050935`, a live `SpecHeap.CellRel` can describe a boxed scalar
or an integer whose concrete decoder rejects its header.

## Minimal reproduction

Start with 56 zero bytes, cursor 56, address 8. Use `Header.write` to
install each header separately. The source cells use their default count.

* `Header.forAllocation .boxed 48 false BoxedScalarKind.uint32.code 4`
  relates to `.boxed (.uint32 0)`. Its zero payload occupies eight bytes.
* `Header.forAllocation .integer 32 false integerSignMagnitudeMarker`
  relates to `.integer 0`. Reading zero limbs yields zero.

## Exact commands

Use the worktree Lake environment to replay the regression.

```sh
lake build Fir.Wasm.Concrete.SpecHeapRead Fir.Compiler.HeapRepresents
lake env leanchecker -v Fir.Wasm.Concrete.SpecHeapRead
```

## Expected semantics

Every related live box and integer decodes to the source payload.

## Actual behavior

`readBoxedScalar` returns `.malformedBoxedHeader 8`.
`readInteger` returns `.malformedIntegerHeader 8`.

## Proof or differential evidence

Lean checked both conjunctions of the old cell relation and actual reader
failure with only the standard axioms. The examples witness a gap in the
local predicate. Neither example establishes a compiler miscompilation.

## Semantic impact

The mixed heap relation alone cannot support the two read steps.

## Classification and triage

The initial image builder writes exact extents and a nonempty magnitude.
The proof predicate must preserve those facts across heap updates.

## Workaround

None.

## Upstream tracking

None.

## Resolution and regression

The relation requires canonical allocation sizes for both kinds and at least
one magnitude limb for an integer. `HeapRel.read_box` and
`HeapRel.read_integer` prove successful decoding on all live related cells.
`HeapRel.unbox` covers the source operation, including immediate inputs.
`HeapRel.represents` still constructs the image on the original domain.
