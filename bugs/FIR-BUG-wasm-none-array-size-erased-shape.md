---
id: FIR-BUG-wasm-none-array-size-erased-shape
status: fixed
classification: fir-semantics
lean-toolchain: leanprover/lean4:v4.37.1
lean-revision: 6be762c4573d467cf3159beda61a8e74cc269a36
phase: wasm
pass: none
discovered-by: proof
first-seen: 2026-12-26
reproduction: bugs/repro/ArraySizeShape.lean
regression: bugs/repro/ArraySizeShape.lean
---

# Summary

The source used to treat a string passed to `Array.size` as a defined
external refusal. The binary helper read the length field instead. Since
`9e6433da0`, the source checks the argument before consulting the host.

## Minimal reproduction

The hand-built final-LCNF entry `testSize` creates the string `abc`, passes
it as the borrowed object argument of `Array.size` after an erased type
argument, and returns the result. Tier 1 ownership accepts the entry.

## Exact commands

From the repository root with the FIR cache environment set, run

```sh
mkdir -p .deps/tmp
export TMPDIR="$PWD/.deps/tmp"
make talos-setup
lake -d .deps/talos-434/project build FirTalos.Binary.ExternalLiveGuard FirTalos.Binary.ExternalOperations
lake -d .deps/talos-434/project env lean --root=bugs/repro bugs/repro/ArraySizeShape.lean
```

## Expected semantics

A private primitive receiving a value outside its Lean type must stop with
`Fault.invalid` before the oracle can answer.

## Actual behavior

At step four the source is calling `Array.size`. At step five it has gone
wrong with an empty trace. The decoded binary currently returns tagged
word 7 (the length 3) without a panic report.

## Proof or differential evidence

The executable guards check acceptance and both source steps. The separate
`#eval targetObservation` reports whether the binary still exhibits the
original behavior. It printed `true` on `057bd4127`.

## Semantic impact

The old defined refusal required a corresponding target failure. The
current source execution goes wrong, so this program no longer refutes
refinement. It also fails the first condition of `SmallRun`.

## Classification and triage

The erased representation permits this hand-built call. No production
of the call by the typed Lean compiler is known.

## Workaround

None needed.

## Upstream tracking

None.

## Resolution and regression

`Spec.external` checks `Request.typed`. Keep the source checks as a
`program-instance` at the `retain-control` stage. The target observation
is diagnostic and imposes no requirement on an invalid call.
