---
id: FIR-BUG-wasm-none-external-resource-limit
status: confirmed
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

Both calls produce the same error. The classifier labels it
`heapMemory` and `allocateObject` even when neither host tries to allocate.

## Proof or differential evidence

`different_limits` compares the concrete replies for the two witnesses.
The problem appears before the observation function is run.

## Semantic impact

A host refusal and exhaustion are already distinct. Distinguishing them
does not ensure that an exhaustion cut describes the reached limit.
The defect concerns the proposed service and its regression fixture.
It does not exhibit a failure of the source checker.

## Classification and triage

This is a target semantics defect in handling an external reply.
The ordinary memory allocator is not involved.

## Workaround

Do not use this service to diagnose which resource the host exhausted.

## Upstream tracking

None.

## Resolution and regression

Carry the oracle's witness through the concrete failure and reindex it
when the interpreter observes the failing call. Check both resource
categories above and the general classification rule.
