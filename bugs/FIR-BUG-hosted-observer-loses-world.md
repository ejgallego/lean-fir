---
id: FIR-BUG-hosted-observer-loses-world
status: confirmed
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

The hosted event observer cannot preserve public observations for every
successful external call. A concrete event omits the pre-state and post-state
world, while the source `Observed.io` event includes `worldAfter`. The current
`HostServices.observe` receives only the target oracle and concrete event.

## Minimal reproduction

Use the supported `externalProgram`, whose public `external : u64 → u64`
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

`collisionExternalRunMatches 0` and `collisionExternalRunMatches 1` both
execute the real import and record `echoConcreteEvent`. The corresponding
source observations are `echoObservation 1` and `echoObservation 2`.

## Proof or differential evidence

`worldEchoOracle_has_no_fixed_observer_law` proves no function with the
current observer type can map the same `(oracle, event)` pair to both values.
The source event is public, and `echoObservation_is_source_observation`
connects each expected value to `Contract.observed`.

## Private-import boundary

For private external declarations, `Spec.publicTrace` filters the source
event, while a successful concrete external call still appends one concrete
event and the current observer always returns one `Observed` value. This is
also a representation mismatch. The current `SelfContained` consumer requires
public imports, so this private case is outside that consumer's domain and is
not needed for the public-world counterexample above.

## Semantic impact

The bridge premise cannot be discharged uniformly from the current concrete
event type for public imports whose source response advances the world. A
per-call observation hypothesis can state the needed equality, but it is not
derivable from `HostServices.observe` when two related starts have the same
oracle and concrete event and different source post-worlds.

## Classification and triage

The ambiguity arises at the hosted event projection. The witness uses
a real supported import and two concrete runs. It refutes the uniform
observer law, leaving the full compiler theorem open.

## Workaround

Carry the source observation (or at least the post-world needed to construct
it) with the concrete event, or change the observer interface so it receives
the response state needed to distinguish calls. Do not change the shared
semantic definitions without coordinator review.

## Upstream tracking

The coordinator has the public import counterexample for review.
No upstream issue has been filed.

## Resolution and regression

Keep the executable supported-import witness and the no-fixed-observer theorem
in `FirTalos.HostedOracleBridge`. The shared `HostServices` and concrete event
definitions remain unchanged in this proof lane.
