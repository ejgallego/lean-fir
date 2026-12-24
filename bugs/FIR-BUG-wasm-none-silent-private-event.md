---
id: FIR-BUG-wasm-none-silent-private-event
status: confirmed
classification: wasm-adapter
lean-toolchain: leanprover/lean4:v4.37.1
lean-revision: 6be762c4573d467cf3159beda61a8e74cc269a36
phase: wasm
pass: none
discovered-by: refinement-proof
first-seen: 2026-12-24
reproduction: integration/talos/FirTalos/HostedExternalVisibility.lean
regression: integration/talos/FirTalos/HostedExternalReplies.lean
---

# Summary

The hosted observer produces one observation per raw event. A successful
private primitive with no report produces no public source observation.

## Minimal reproduction

Start from related traces, for example two empty traces. Take a well-formed
non-panicCore external request with private metadata. Give the source and
the corresponding concrete import successful replies with no report. The
source records the request name, result and world. The concrete adapter
appends the request event to its raw trace, including on a silent reply.

## Exact commands

```sh
mkdir -p .deps/tmp
export TMPDIR="$PWD/.deps/tmp"
export LAKE_CACHE_DIR="$(bash scripts/fir-lake-cache-path.sh)" LAKE_ARTIFACT_CACHE=true LAKE_RESTORE_ARTIFACTS=true
make talos-setup
cd .deps/talos-434/project
lake build FirTalos.HostedExternalVisibility FirTalos.HostedExternalReplies
```

## Expected semantics

The public traces should both be unchanged. The call may still update
the heap and return a value. A private call with a report should add the
report, and public I/O should remain visible.

## Actual behavior

`HostedExecution.rawAt` uses `mapEvents` with a total observer.
From empty traces this yields one target observation and zero public
source observations. The mismatch is independent of the observation
chosen by the service.

## Proof or differential evidence

`externalImport_oracle_ok_atTime` proves that a real resolved import pushes
the concrete event on success. `privateNoReportEvent_isPrivate` proves the
matching event is filtered out by the source projection.
`traceRel_privateNoReport_externalObstruction` shows the resulting length
contradiction for every related prefix. These are local transition facts.
They do not assert that a particular checked entry reaches such a call.

## Semantic impact

Exact public trace preservation across a silent primitive call fails even
if both heaps, return values and worlds agree.

## Classification and triage

Hosted adapter gap at FIR revision `6ffc222cb`. The integrator owns the
shared trace projection. An optional observation and a filtering projection
must preserve public calls and private reports, including their order.

## Workaround

The visible call rule requires public I/O or a report.

## Upstream tracking

None.

## Resolution and regression

Open. Keep the raw-event append fact. Check that a revised projection
hides the event while preserving visibility for reports and public I/O.
