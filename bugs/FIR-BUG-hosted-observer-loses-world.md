---
id: FIR-BUG-hosted-observer-loses-world
status: fixed
classification: fir-semantics
lean-toolchain: leanprover/lean4:v4.37.0-rc2
lean-revision: 97c12b4b3a30da846df0acb6ea9bedffa21428ea
phase: wasm
pass: none
discovered-by: proof-counterexample
first-seen: 2026-12-24
reproduction: integration/talos/FirTalos/HostedOracleBridge.lean
regression: integration/talos/FirTalos/HostedOracleBridge.lean
---

# Summary

At `1422900e4` the hosted observer could lose the post-call world of a
public external call. The concrete event lacked the field needed by the
source `Observed.io` event. The observer receives only the target oracle
and concrete event.

## Minimal reproduction

At that revision, use the supported `externalProgram`, whose public `external : u64 → u64`
import is called with 90. Run its emitted module through the production
Talos adapter and resolver at initial worlds 0 and 1. A single oracle returns
90 and advances the world by one. Both executions record the same concrete
event, but the required source observations have `worldAfter` 1 and 2.

## Exact commands

```sh
export LAKE_CACHE_DIR="$(bash scripts/fir-lake-cache-path.sh)"
export LAKE_ARTIFACT_CACHE=true LAKE_RESTORE_ARTIFACTS=true
make talos-setup
cd .deps/talos-434/project
lake build FirTalos.HostedOracleBridge
```

## Expected semantics

For a successful public import, the mapped concrete event equals the
`observed` result for the source external event, including its post-world.

## Actual behavior

At the affected revision, the two runs had identical concrete event fields.
The expected source observations were `echoObservation 1` and `echoObservation 2`.

## Proof or differential evidence

At `1422900e4`, `worldEchoOracle_has_no_fixed_observer_law` showed that one
observer could not map the identical input to both required values.
`echoObservation_is_source_observation` links the expected observations to
`Contract.observed`.

## Private-import boundary

For private external declarations, `Spec.publicTrace` filters the source
event, while a successful concrete external call still appends one concrete
event and the current observer always returns one `Observed` value. This is
also a representation mismatch. The current `SelfContained` consumer requires
public imports, so this private case is outside that consumer's domain and is
not needed for the public-world counterexample above.

## Semantic impact

A public observer must identify a particular call's post-world even after
later calls change the current world.

## Classification and triage

The producer of the concrete trace owns this invariant. A response already
carries the world that needs to be recorded.

## Workaround

None needed after the producer fix.

## Upstream tracking

No upstream issue was filed.

## Resolution and regression

`ConcreteRuntimeState.applyExternalResponse` now writes the response world
to both the runtime and `ConcreteExternalEvent.worldAfter`.
`collisionExternalRunMatches` checks both values on runs starting at 0 and 1.
`worldEchoOracle_observer` supplies a single observer for all successful
replies of the advancing echo oracle. `HostServices.observe` keeps its type.
