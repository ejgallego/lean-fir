---
id: FIR-BUG-wasm-none-external-resource-limit
status: fixed
classification: fir-semantics
lean-toolchain: leanprover/lean4:v4.37.1
lean-revision: 6be762c4573d467cf3159beda61a8e74cc269a36
phase: wasm
pass: none
discovered-by: refinement-proof
first-seen: 2026-12-25
reproduction: bugs/repro/HostedEventArguments.lean
regression: bugs/repro/HostedEventArguments.lean
---

# Summary

The proposed hosted service at `c30041ba4` and the service fixture at
`f4304a2bb` discard an external oracle's exhaustion witness. They report
a linear-memory request of 2^32 + 1 bytes regardless of the resource.
The existing `externalImplOfOracle` adapter also loses the witness by
encoding exhaustion as a malformed-source error.

## Minimal reproduction

Answer the same ordinary request twice. The first host reports a call
stack limit of one frame when it needs two. The second reports a code
limit of three units when it needs seven. Both have evidence of exceeding
their respective limits.

## Exact commands

From the repository root, run

```sh
mkdir -p .deps/tmp
export TMPDIR="$PWD/.deps/tmp"
export LAKE_CACHE_DIR="$(bash scripts/fir-lake-cache-path.sh)" LAKE_ARTIFACT_CACHE=true LAKE_RESTORE_ARTIFACTS=true
make talos-setup
cd .deps/talos-434/project
lake build FirTalos.HostedOracleBridge FirTalos.HostedExternalReplies
lake env lean ../../../bugs/repro/HostedEventArguments.lean
```

## Expected semantics

The trap reports the supplied resource, operation, request and available
capacity. The step index belongs to the target invocation and should be
set when the target reaches the call.

## Actual behavior

Before the fix both calls produced the same error. The fixture led the
classifier to report `heapMemory` and `allocateObject` even when neither
host tried to allocate. The ordinary adapter returned the same message,
`target oracle exhausted`, for both limits.

## Proof or differential evidence

Before the adapter fix, `different_limits` proved equality of the concrete
replies even though the two resource kinds differed. The problem appeared
before the observation function ran.

## Semantic impact

A host refusal and exhaustion are already distinct. Distinguishing them
does not ensure that an exhaustion cut describes the reached limit.
The defect concerns the external adapter, the proposed service and
the regression fixture. The source checker is unaffected.

## Classification and triage

This is a target semantics defect in handling an external reply.
The ordinary memory allocator is not involved.

## Workaround

None required after the fix.

## Upstream tracking

None.

## Resolution and regression

`ConcreteError.hostExhausted` carries the witness through the import to
`classifyHeapTrap`. The interpreter supplies the reached step index.
`different_limits` now proves the two replies differ. For an arbitrary
oracle witness, `external_limit_observed` checks the adapter and classifier
and `externalImport_oracle_exhausted_atTime` checks the import step,
including the trace and world.
