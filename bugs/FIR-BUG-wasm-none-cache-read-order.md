---
id: FIR-BUG-wasm-none-cache-read-order
status: confirmed
classification: fir-semantics
lean-toolchain: leanprover/lean4:v4.37.1
lean-revision: 6be762c4573d467cf3159beda61a8e74cc269a36
phase: wasm
pass: none
discovered-by: refinement-proof
first-seen: 2026-12-25
reproduction: bugs/repro/CacheOrder.lean
regression: none
---

# Summary

A closed-lazy cache can have the right values and different list orders in
the source and the target. Requiring positional agreement with the actual
source globals loses a reachable state.

## Minimal reproduction

Start with empty caches and call the regular entry `main`. It reads the
nullary constants `first` and `second` in that order, then returns the second
value. Both are closed-lazy UInt64 constants.

## Exact commands

From the repository root, run

```sh
mkdir -p .deps/tmp
export TMPDIR="$PWD/.deps/tmp"
export LAKE_CACHE_DIR="$(bash scripts/fir-lake-cache-path.sh)" LAKE_ARTIFACT_CACHE=true LAKE_RESTORE_ARTIFACTS=true
make talos-setup
cd .deps/talos-434/project
lake build FirTalos.HostedExternalVisibility
lake env lean ../../../bugs/repro/CacheOrder.lean
```

## Expected semantics

Source and target should return two and preserve both cache bindings.
A simulation using `CachesRel` on the executing globals and the target
readback would additionally require every position to have the same name.

## Actual behavior

The source prepends newly cached entries. The target reads occupied slots
in declaration order. Before the return and at target readback, the names
are in opposite orders.

## Proof or differential evidence

At `87a514b6e` the ownership check and hosted compilation succeed.
The guards check the values of both lookups and the following orders.

| Execution point | Keys |
| --- | --- |
| Source step 14, about to return | second, first |
| Target step 30, about to return | first, second |
| Target final state | first, second |

Both machines terminate with the expected scalar at world zero.

## Semantic impact

This falsifies positional agreement with the running source globals.
`ResultRel` allows a different representative for the final state. The
example therefore leaves behavioral correctness open.

## Classification and triage

The proof needs to transport named lookups to the target projection and
justify its choice of a source representative at return.

## Workaround

None required for execution. Sorting the interpreter's globals would
change the object under proof.

## Upstream tracking

None.

## Resolution and regression

Open. Prove lookup and publication preservation independently of insertion
order and retain the two distinct calls as a check.
