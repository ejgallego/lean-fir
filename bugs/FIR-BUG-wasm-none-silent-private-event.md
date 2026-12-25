---
id: FIR-BUG-wasm-none-silent-private-event
status: fixed
classification: wasm-adapter
lean-toolchain: leanprover/lean4:v4.37.1
lean-revision: 6be762c4573d467cf3159beda61a8e74cc269a36
phase: wasm
pass: none
discovered-by: refinement-proof
first-seen: 2026-12-24
reproduction: integration/talos/FirTalos/HostedExternalVisibility.lean
regression: integration/talos/FirTalos/HostedExternalAdvance.lean
---

# Summary

The hosted observer used to produce one observation per raw event. A
successful private primitive with no report has no public source observation.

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
lake build FirTalos.HostedExternalVisibility FirTalos.HostedExternalAdvance FirTalos.HostedPanicAdvance
```

## Expected semantics

The public traces should both be unchanged. The call may still update
the heap and return a value. A private call with a report should add the
report, and public I/O should remain visible.

## Actual behavior

At `e6d726dbd`, `HostedExecution.rawAt` used `mapEvents` with a total observer.
From empty traces this yields one target observation and zero public
source observations. The mismatch is independent of the observation
chosen by the service.

## Proof or differential evidence

At `e6d726dbd`, `privateNoReportEvent_isPrivate` and
`traceRel_privateNoReport_externalObstruction` showed the length mismatch
for every related prefix. The real resolved import still appends its event,
as proved by `externalImport_oracle_ok_atTime`.

## Semantic impact

Exact public trace preservation across a silent primitive call failed even
if both heaps, return values and worlds agree.

## Classification and triage

Hosted adapter gap at FIR revision `6ffc222cb`. The integrator owns the
shared trace projection. An optional observation and a filtering projection
must preserve public calls and private reports, including their order.

## Workaround

Previously the call rule required public I/O or a report. That premise has been removed.

## Upstream tracking

None.

## Resolution and regression

The hosted service returns an optional observation. `filterMapEvents`
projects finite behavior traces and exhaustion cuts in order. An infinite
sequence of imports with a final hidden tail diverges silently after the
last visible world, or at the initial world when every import is hidden.

`CodeImage.advance_externalCall` uses `externalEvent_isPublic`, `OracleRel`
and `traceRel_pushExternalReply` to handle both visibility cases in one
transition. The service must agree with the optional oracle observation
at the reached call. The raw event still contributes to the capacity budget.

The four `checkImportProjection` guards in `HostedExternalVisibility.lean`
require the Tier 1 ownership checker to accept the entry. They compile it
with the hosted backend, resolve the export and imports, initialize the
instance, and compare the source steps with the hosted return machine.
Both executions pass 90 to the import, return 90 at world 17 and record
one raw event.
The public projection is empty for a private call without a report, contains
the report for a private reporting call, and retains a public I/O event
with its original report field for both public cases.

The separate `panicCore` protocol still requires the service to report the
pre-release message at the invocation. This fix supplies no general way
to recover that message from a pointer in a raw event.
