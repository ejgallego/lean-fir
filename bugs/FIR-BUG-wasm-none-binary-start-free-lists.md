---
id: FIR-BUG-wasm-none-binary-start-free-lists
status: fixed
classification: fir-semantics
lean-toolchain: leanprover/lean4:v4.37.1
lean-revision: 6be762c4573d467cf3159beda61a8e74cc269a36
phase: wasm
pass: none
discovered-by: refinement-proof
first-seen: 2026-12-25
reproduction: bugs/repro/BinaryStartFreeLists.lean
regression: bugs/repro/BinaryStartFreeLists.lean
---

# Summary

The emitted allocator keeps the heads of its free lists in bytes 0 to 1023.
At `cb287b468`, `binaryHeapRel` said nothing about these bytes. A start state that
the contract called legal could therefore hold any values there, and the first
allocation trapped. So `Contract.Correct binaryModel prims` was false as stated.

## Minimal reproduction

`fun x => (x, 0)`, accepted by both ownership checkers. The source heap is empty.
The target memory ends at the frontier and all its bytes are 1.

## Exact commands

From `.deps/talos-434/project`, after `make talos-check`:

```sh
lake env lean ../../../bugs/repro/BinaryStartFreeLists.lean
```

## Expected semantics

The source returns a pair. `MeetsContract` asks for a related result from every
related start.

## Actual behavior

With zeros below the frontier the bytes return the pair. With ones they end in
`unreachable`: the allocator reads a head, finds no dead block there and stops.
`binaryModel` reads this as `goesWrong`. The bytes still do this. The start with ones
is no longer a legal start.

## Proof or differential evidence

At `cb287b468` the reproduction proved `binaryHeapRel` for this start and every value
of the bytes. It now proves `zero_related` and `ones_not_related`, and it still runs
the compiled bytes from both starts.

## Semantic impact

The statement for bytes covered starts that no real caller produces. After a real
call the free lists are valid. The compiler needs no change. No proof was affected,
since the programs proved so far for bytes do not allocate.

## Classification and triage

A defect of the binary model, not of `Contract.lean`: `HeapRel` is a field that the
model chooses. The hosted model is not affected.

## Workaround

None.

## Upstream tracking

None. Lean is not involved.

## Resolution and regression

`binaryHeapRel` now asks for a list of released blocks with `BinaryBlocks`. If the
address space has room above the report range, this says:

- the table and the links in memory describe exactly these blocks (`FreeLists`);
- the blocks lie below the frontier and apart from the live objects (`Blocks`);
- the blocks start at or above the end of the report range, because every call
  writes that range.

The start states from `binaryHeapRel_represents` have zeros in the table and no
released blocks. The proved steps of the binary model keep the property: the panic
reports, the array reads with a new reference, and the calls without an allocation.
`binaryInitialStore_ready` shows that the store before a call has the same free lists
and the same frontier. It assumes that the module exports the emitted function for
the frontier. This is proved for the modules of `BinaryPureCompiled`, not yet for
every compiled module.

The regression proves that the start with ones is not related, for every source heap,
and that the start with zeros is.
