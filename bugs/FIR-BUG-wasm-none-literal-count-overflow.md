---
id: FIR-BUG-wasm-none-literal-count-overflow
status: confirmed
classification: fir-semantics
lean-toolchain: leanprover/lean4:v4.37.1
lean-revision: 6be762c4573d467cf3159beda61a8e74cc269a36
phase: wasm
pass: none
discovered-by: refinement-proof
first-seen: 2026-12-25
reproduction: bugs/repro/OverflowLiteral.lean
regression: none
---

# Summary

A string with at least 2^32 UTF-8 bytes or a natural number with at least
2^32 limbs cannot fit in wasm32 memory. The hosted allocator reports an
unrepresentable header count before it tests the allocation request.

## Minimal reproduction

Quantify over an arbitrary value satisfying either length condition. No
concrete multi-gigabyte allocation is needed to check these proofs.

## Exact commands

From the repository root, run

```sh
mkdir -p .deps/tmp
export TMPDIR="$PWD/.deps/tmp"
export LAKE_CACHE_DIR="$(bash scripts/fir-lake-cache-path.sh)" LAKE_ARTIFACT_CACHE=true LAKE_RESTORE_ARTIFACTS=true
make talos-setup
cd .deps/talos-434/project
lake build FirTalos.HostedSteps
lake env lean ../../../bugs/repro/OverflowLiteral.lean
```

## Expected semantics

Source evaluation succeeds. A single-step simulation that allows resource
exhaustion for an allocation too large for memory needs a real exhaustion
trap and a corresponding cut, or a premise ruling that step out.

## Actual behavior

`allocateString` and `allocateNatural` narrow the count with `uint32Field`
before calling `allocateObject`. The resulting `headerValueOverflow`
reaches the runtime trap unchanged. The capacity theorem returns
`Payload.Overflow` and the hosted memory exhaustion classifier does not
recognize the trap.

## Proof or differential evidence

At `87a514b6e` the Lean file proves source success, failure to fit for
any cursor, the exact hosted traps and absence of `Payload.Cut` for both
payload kinds. For strings it also proves the source heap charge exceeds
`floorBytes`. The printed dependencies contain only standard Lean axioms.

## Semantic impact

Tier 1 and Wasm literal checks impose no count bound. An unconditional
simulation of the runtime literal step must cover these values. This does
not establish a failure of the contract on a small execution.

## Classification and triage

The two count producers know the requested payload size. An overflow
of either count entails an address space shortage for the actual aligned
request. Other header errors need separate justification.

## Workaround

None in the proof. The existing small-run literal lemma uses a post-step
budget that the general step does not assume.

## Upstream tracking

None.

## Resolution and regression

Open. Classify the real oversized request at its producer. Preserve
successful allocations and unrelated header checks.
