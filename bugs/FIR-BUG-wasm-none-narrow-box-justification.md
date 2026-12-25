---
id: FIR-BUG-wasm-none-narrow-box-justification
status: confirmed
classification: wasm-adapter
lean-toolchain: leanprover/lean4:v4.37.1
lean-revision: 6be762c4573d467cf3159beda61a8e74cc269a36
phase: wasm
pass: none
discovered-by: refinement-proof
first-seen: 2026-12-25
reproduction: integration/talos/FirTalos/Binary/LinkerBox.lean
regression: none
---

# Summary

The strict host guard in `Hosting.lean` admits out-of-range physical inputs
to narrow boxing. The host truncates them. The emitted helpers tag the entire
input word. This prevents instantiating `operation_box` for the narrow kinds
over any related store admitting `MemRel`.

## Minimal reproduction

Take a host store with a related source heap and an empty release list.
Supply the single argument `.i32 256` to UInt8 boxing or `.i32 65536` to
UInt16 boxing. Use the corresponding adapted resident function in an
import-free module, with at least one page for UInt16 scratch space.

## Exact commands

From the prepared Talos project after `make talos-setup` at the repository root,
run `lake build FirTalos.Binary.LinkerBox`.

## Expected semantics

A call admitted by the strict guard must permit the linker to relate the
result of the hosted helper to the emitted helper on the same physical word.

## Actual behavior

The host returns `.i32 1` in both cases. The emitted code returns `.i32 513`
and `.i32 131073`, respectively. At the discovery revision, the fallback arm
of `Hosting.Fine` gives `True` for every boxing operand. A witness of
`MemRel` therefore justifies both calls, even under `CallGuard.strict`.

## Proof or differential evidence

`FirTalos.Linking.boxUInt8_mismatch_256` and
`FirTalos.Linking.boxUInt16_mismatch_65536` each prove the hosted returns and
termination of the adapted resident helper for the same input. The
`narrowRange` hypothesis in `operation_box` would imply `256 < 256` or
`65536 < 65536` on these calls.

## Semantic impact

This is a mismatch in the linking theorem's admitted call domain. Neither
witness demonstrates a miscompilation of a well-typed source scalar.

## Classification and triage

The hosted guard needs the scalar range evidence established at source calls.
The two narrow cases remain outside the unconditional coverage count until a
compiled consumer discharges the premise.

## Workaround

none

## Upstream tracking

none

## Resolution and regression

Open. Retain both unguarded witnesses when checking a guard change.
