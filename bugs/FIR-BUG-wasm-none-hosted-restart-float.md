---
id: FIR-BUG-wasm-none-hosted-restart-float
status: fixed
classification: wasm-adapter
lean-toolchain: leanprover/lean4:v4.37.1
lean-revision: 6be762c4573d467cf3159beda61a8e74cc269a36
phase: wasm
pass: none
discovered-by: refinement-proof
first-seen: 2026-12-25
reproduction: bugs/repro/FloatRestart.lean
regression: integration/talos/FirTalos/TailCallRefinement.lean
---

# Summary

The hosted instruction predicate rejected two operations that the checked
tail-call pass emits when a floating-point local must start at zero on each
recursive entry.

## Minimal reproduction

A function returns its scratch local when the argument is zero and calls
itself with argument zero otherwise. The scratch local has type `.float32`
or `.float`. Both modules validate. Replacing the self call with a loop
must restore the fresh zero before the back edge.

## Exact commands

From the checkout containing the probe, run

```sh
mkdir -p .deps/tmp
export TMPDIR="$PWD/.deps/tmp"
export LAKE_CACHE_DIR="$(bash scripts/fir-lake-cache-path.sh)" LAKE_ARTIFACT_CACHE=true LAKE_RESTORE_ARTIFACTS=true
make talos-setup
cd .deps/talos-434/project
lake build FirTalos.HostedTrace
lake env lean ../../../bugs/repro/FloatRestart.lean
```

## Expected semantics

Execution of the generated restart clears the selected locals, preserves
the host and transfers control to the next iteration.

## Actual behavior

Before the repair, `hostedAtomic` rejected `.f32ReinterpretI32` and
`.f64Const 0`. The hosted step could not execute the generated reset.

## Proof or differential evidence

The probe checks that the adapter accepts both inputs and both rewritten
outputs and that each rewrite replaces one call. It then checks every
instruction translated from the actual local initialization sequence.
The UInt32 and UInt64 controls already pass.

## Semantic impact

The general Wasm tail-call theorem requires `RestartInstructionsAtomic`.
Validated symbolic modules can violate this premise for the hosted
interpreter. This example alone makes no reachability claim about the
LCNF compiler.

## Classification and triage

The checked symbolic rewrite and the adapter agree on how to express zero.
The hosted interpreter owns the acceptance predicate.

## Workaround

None.

## Upstream tracking

None.

## Resolution and regression

`hostedAtomic` now accepts the two instructions. The success and trap
proofs show that they preserve the host. `hostedRestartAtomic` proves
the general restart premise and `rawAt_tailCall_behaviorMatch` applies it.
The regression checks both floating-point cases and both integer controls.
