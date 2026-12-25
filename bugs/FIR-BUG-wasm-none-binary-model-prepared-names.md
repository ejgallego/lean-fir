---
id: FIR-BUG-wasm-none-binary-model-prepared-names
status: fixed
classification: fir-semantics
lean-toolchain: leanprover/lean4:v4.37.1
lean-revision: 6be762c4573d467cf3159beda61a8e74cc269a36
phase: wasm
pass: none
discovered-by: invariant-check
first-seen: 2026-12-25
reproduction: bugs/repro/BinaryModelPreparedNames.lean
regression: bugs/repro/BinaryModelPreparedNames.lean
---

# Summary

`BinaryModel` reads `binarySlots` and `BinaryBlocks` (`ClosureTables.ofModule`)
directly from `art.linked` after `BinaryNames.prepare`, yielding encoded
`#fir$.<hex>` names instead of original source names for non-plain declarations
(`memory`, `fir_*`, or non-ordinary Lean names).

## Minimal reproduction

A Tier-1 `Accepted` module with a `.closedLazy` constant named `fir_const` and a
regular entry `entry` reading `fir_const`.

## Exact commands

From `.deps/talos-434/project`, after `make talos-check`:

```sh
lake env lean ../../../bugs/repro/BinaryModelPreparedNames.lean
```

## Expected semantics

`binarySlots art` should report the source declaration names (`[`fir_const]`),
and `BinaryBlocks art.linked` should look up closure targets by source name so
that `LegalInput.entrySlot`, `CachesRel`, and `HeapRel` agree with `Spec`.

## Actual behavior

Before `eb82f52f9`, the following held.

`compileBinaryArtifact` (`Fir/Compiler/Contract.lean:723`) runs
`BinaryNames.prepare` before linking, renaming `fir_const` in
`linked.initializers` and `linked.closureDispatch` to `binaryName `fir_const`
(`#fir$.sceoo...`). `binarySlots art` therefore omits `` `fir_const ``, and
`ClosureTables.ofModule art.linked` fails to resolve closures whose target
function is non-plain.

## Proof or differential evidence

The original witness at `1bd044b90` recorded the following result.

`bugs/repro/BinaryModelPreparedNames.lean` confirms `Spec.checkTier1Ownership`
accepts `entry`, `compileBinaryArtifact` succeeds, and
`` `fir_const ∈ binarySlots art `` is `false` while
`binaryName `fir_const ∈ binarySlots art` is `true`.

## Semantic impact

Breaks `LegalInput.entrySlot`, `CachesRel`, and `binaryHeapRel` for accepted
programs containing non-plain declaration names (`fir_*`, `memory`, or
non-ordinary Lean names).

## Classification and triage

Defect in `integration/talos/FirTalos/Binary/BinaryModel.lean` (`binarySlots`,
`BinaryBlocks`). Routed to W6 (`BinaryModel` owner).

## Workaround

none

## Upstream tracking

none

## Resolution and regression

At `eb82f52f9`, `binarySlots` and the closure tables used by `BinaryBlocks`
read `art.source`. The compiled regression checks the linked initializer
has its prepared name and only the source name appears in the model's slots.
The `SourceNames` probe in `BinaryModelProbes.lean` also checks dispatch order
and the capture descriptors.
