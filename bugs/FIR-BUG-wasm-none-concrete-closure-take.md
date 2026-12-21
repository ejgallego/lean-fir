---
id: FIR-BUG-wasm-none-concrete-closure-take
status: confirmed
classification: wasm-adapter
lean-toolchain: leanprover/lean4:v4.37.0-rc2
lean-revision: 97c12b4b3a30da846df0acb6ea9bedffa21428ea
phase: wasm
pass: none
discovered-by: differential-test
first-seen: 2026-12-21
reproduction: bugs/repro/Ownership.lean
regression: bugs/repro/ownership.mjs
---

# Summary

The concrete JavaScript host exposes an exclusive capture when a shared
closure supplies it to a callback.

## Minimal reproduction

Box 41 as UInt64. Partially apply a function to this box, retain the closure
once, then apply it to an erased argument. The callback reads `isShared` on
the capture, releases it and returns the boxed flag. The caller releases
the remaining closure reference and unboxes the result. Omit the retain
and final release for the exclusive control.

## Exact commands

From the repository root with the toolchain cache environment in AGENTS.md,
run both ownership checks. The last command exits with status 1 while any
comparison disagrees.

```sh
export TMPDIR="$PWD/.deps/tmp"
mkdir -p "$TMPDIR"
lake build +Fir.Wasm.Emit.Examples:olean
lake env lean --run bugs/repro/Ownership.lean "$TMPDIR/ownership"
node bugs/repro/ownership.mjs "$TMPDIR/ownership"
```

## Expected semantics

A shared take spends one closure reference and retains each heap capture.
The remaining closure and the callback each own the capture, so the flag
is 1. A last-owner take transfers it with no increment and the flag is 0.

## Actual behavior

The retained case returns 0 through `ConcreteHost`. Its matching and projection
methods read the fields without transferring ownership. `SemanticHost` and
the source return 1. All three return 0 for the direct call.

## Proof or differential evidence

On `99d644083`, both ordinary and filtered lowering give these answers.
Lean checks `WasmSupported` for the hand-built inputs. The two validation
APIs execute the generated module with its generated manifest. The
concrete validation gate accepts these inputs.

## Semantic impact

The callback can branch on a false claim of exclusive ownership.
The result concerns the JavaScript host boundary. It establishes no
discrepancy in the resident linker, the Talos model or Lean-generated code.

## Classification and triage

Track the concrete artifact adapter separately from the earlier semantic
host fix in FIR-BUG-wasm-none-closure-application-ownership.

## Workaround

None.

## Upstream tracking

None.

## Resolution and regression

Open. Preserve the positive and negative controls and both lowering paths.
