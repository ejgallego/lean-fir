---
id: FIR-BUG-wasm-none-public-report-collision
status: confirmed
classification: wasm-adapter
lean-toolchain: leanprover/lean4:v4.37.1
lean-revision: 6be762c4573d467cf3159beda61a8e74cc269a36
phase: wasm
pass: none
discovered-by: proof-counterexample
first-seen: 2026-12-25
reproduction: bugs/FIR-BUG-wasm-none-public-report-collision.lean
regression: none
---

# Summary

A public scalar import can return different reports for the same concrete
event, even when the two hosts satisfy `Hosts` and `Frugal` and the event
includes the final world.

## Minimal reproduction

Use the ownership-checked `externalProgram` with a public `external` and a
closed lazy entry. Start at world 0 or 1. One source oracle and one target
oracle return 90 on input 90 with unchanged heaps. Both set the world to
`max w 17`. The report is `"A"` when the initial world is zero and `"B"`
otherwise. Neither call invokes `panicCore`.

## Exact commands

From the checkout containing the two files in `bugs/`, run

```sh
mkdir -p .deps/tmp
export TMPDIR="$PWD/.deps/tmp"
export LAKE_CACHE_DIR="$(bash scripts/fir-lake-cache-path.sh)" LAKE_ARTIFACT_CACHE=true LAKE_RESTORE_ARTIFACTS=true
make talos-setup
cd .deps/talos-434/project
lake build FirTalos.HostedExternalVisibility
lake env lean ../../../bugs/FIR-BUG-wasm-none-public-report-collision.lean
```

## Expected semantics

`OracleRel` requires the target reply to supply the corresponding
`Observed.io`, including the report. The hosted observer should preserve
that observation for each reached successful public import.

## Actual behavior

`externalImplOfOracle` discards the observation. `ConcreteExternalRequest.event`
retains the name, parameter kinds, argument lanes, result kind, result lane
and final world. All six fields coincide. The observer receives the same
target oracle and the same event twice.

## Proof or differential evidence

At `0236bb5ce`, the two `PublicReport.check` guards run the ownership
checker, the source steps and the hosted compiler, resolver, initialization
and return machine. Each verifies all six concrete fields and its distinct
public report. `PublicReport.hosts` and `PublicReport.frugal` prove the
contract hypotheses for any heap relation. `PublicReport.no_pair` proves
that the two local observation obligations for the typed request cannot
both hold, for *any* initial runtime heaps at worlds 0 and 1.
`PublicReport.no_law` rules out a uniform observer for this oracle.

## Semantic impact

The general external step cannot derive a fixed event-only observer law
from these host assumptions. The per-invocation theorem remains valid under
its stated observation hypothesis. This example concerns that hypothesis.
It does not claim a counterexample to every model of `Correct`.

## Classification and triage

The adapter sees the oracle observation at the successful reply. Carrying
that evidence forward is a shared runtime decision. A snapshot limited to
the `panicCore` path would leave this ordinary public call unchanged.

## Workaround

None.

## Upstream tracking

None.

## Resolution and regression

Unresolved. Check both executions when changing the shared event producer.
