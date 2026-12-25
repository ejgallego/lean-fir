---
id: FIR-BUG-wasm-none-binary-model-closures-empty
status: fixed
classification: fir-semantics
lean-toolchain: leanprover/lean4:v4.37.1
lean-revision: 6be762c4573d467cf3159beda61a8e74cc269a36
phase: wasm
pass: none
discovered-by: invariant-check
first-seen: 2026-12-25
reproduction: bugs/repro/BinaryModelClosuresEmpty.lean
regression: bugs/repro/BinaryModelClosuresEmpty.lean
---

# Summary

`binaryClosures art` computes `moduleClosures art.linked` from
`art.linked.runtimeOperations`, which is always empty on every compiled
`BinaryArtifact`, making `binaryModel.represents` vacuous for all heaps
containing closures.

## Minimal reproduction

Any `art : BinaryArtifact` produced by `compileBinaryArtifact program entries = .ok art`.

## Exact commands

From `.deps/talos-434/project`, after `make talos-check`:

```sh
lake env lean ../../../bugs/repro/BinaryModelClosuresEmpty.lean
```

## Expected semantics

`binaryClosures art` should report the closure `(target, captureKinds)` shapes
supported by the compiled artifact so `TargetModel.represents` covers heaps
containing closures.

## Actual behavior

Before `eb82f52f9`, the following held.

`compileBinaryArtifact` (`Fir/Compiler/Contract.lean:730`) requires
`art.linked.runtimeOperations.isEmpty = true`, while
`Fir.Wasm.Concrete.SpecHeap.moduleClosures` (`Fir/Compiler/HeapClosures.lean:154`)
extracts closure shapes solely by filtering `m.runtimeOperations.toList`. Hence
`binaryClosures art = []` identically on every compiled binary.

## Proof or differential evidence

The original witness at `1bd044b90` recorded the following result.

`bugs/repro/BinaryModelClosuresEmpty.lean` proves `binaryClosures_always_nil`
using only standard axioms (`propext`, `Classical.choice`, `Quot.sound`):
`compileBinaryArtifact program entries = .ok art → binaryClosures art = []`.

## Semantic impact

Makes the closure case of `TargetModel.represents` vacuous on Tier 3 (`Known [] (.closure ..)` is `False`).

## Classification and triage

Defect in `integration/talos/FirTalos/Binary/BinaryModel.lean` (`binaryClosures`).
Routed to W6 (`BinaryModel` owner).

## Workaround

none

## Upstream tracking

none

## Resolution and regression

At `eb82f52f9`, `binaryClosures` reads `art.source`. The checked regression
establishes that the linked operation list yields no shapes and that a resolved
source partial application belongs to `binaryClosures art`. The compiled
`SourceNames` probe in `BinaryModelProbes.lean` also checks a nonempty closure
list containing the original target name.
