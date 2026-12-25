---
id: FIR-BUG-wasm-none-string-pushn-multilimb-oom
status: fixed
classification: compiler
lean-toolchain: leanprover/lean4:v4.37.1
lean-revision: 6be762c4573d467cf3159beda61a8e74cc269a36
phase: wasm
pass: none
discovered-by: differential-test
first-seen: 2026-12-25
reproduction: bugs/repro/StringPushnMultilimbOom.lean
regression: bugs/repro/StringPushnMultilimbOom.lean
---

# Summary

`ResidentString.pushnFunction` validates its `Nat` count via
`ResidentNumeric.validateNaturalName` before `oomWhenTrue`, so valid multi-limb
`Nat` counts (`≥ 2^64`) trap without writing the `0xFFFFFFFF` OOM frontier mark,
causing `BinaryModel` to misclassify exhaustion as `.goesWrong`.

## Minimal reproduction

A Tier-1 `Accepted` program calling `String.Internal.pushn "" 'a' (2 ^ 64)`.

## Exact commands

From `.deps/talos-434/project`, after `make talos-check`:

```sh
lake env lean ../../../bugs/repro/StringPushnMultilimbOom.lean
```

## Expected semantics

Since repeating a character `2^64` times cannot fit in Wasm32 linear memory,
`pushnFunction` should write `oomFrontierMark` (`0xFFFFFFFF`) via
`ResidentAllocator.oomTrapName` before trapping (as `ResidentArray.decodeAllocationCount`
and `ResidentByteArray.decodeRequestedCapacity` already do for multi-limb counts),
so `BinaryModel.trappedBehavior` classifies the trap as `.exhausted`.

## Actual behavior

`ResidentString.pushnFunction` (`Fir/Wasm/Emit/ResidentString.lean:1136-1140`)
invokes `validateNatural countParam`, which calls
`ResidentNumeric.validateNaturalName` (`Fir/Wasm/Emit/ResidentNumeric.lean:159-170`).
That helper checks `headerAux1Offset == 1` via plain `trapUnlessTrue`
(`.unreachable`) without marking the frontier. In Talos, the trap leaves the
frontier at `66648` (`≠ 0xFFFFFFFF`), and `trappedBehavior` returns `.goesWrong`.

## Proof or differential evidence

`bugs/repro/StringPushnMultilimbOom.lean` verifies `Spec.checkTier1Ownership`
accepts `runPushn`, compiles it through `typedBinaryBackend`, and observes
`trap=unreachable, frontier=66648, read as: goesWrong (0 reports)`.

## Semantic impact

Directly falsifies `Contract.Correct binaryModel prims` (`CompilerV2Goal`) and
breaks host OOM classification for `String.Internal.pushn` with multi-limb
`Nat` counts.

## Classification and triage

W7 emitter bug in `Fir/Wasm/Emit/ResidentString.lean` (`pushnFunction`). Routed
to W7 (`Astra`).

## Workaround

none

## Upstream tracking

none

## Resolution and regression

The emitted helper validates the complete natural and sends counts of more
than one limb to the marked OOM trap before reading one-limb parts. The
compiled Tier 1 witness now reports `.exhausted`. The resident string client
checks the same boundary in a Wasm engine and rewinds before allocating again.
