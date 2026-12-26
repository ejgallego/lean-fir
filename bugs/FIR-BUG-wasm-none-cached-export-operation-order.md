---
id: FIR-BUG-wasm-none-cached-export-operation-order
status: fixed
classification: compiler
lean-toolchain: leanprover/lean4:v4.37.1
lean-revision: 6be762c4573d467cf3159beda61a8e74cc269a36
phase: wasm
pass: none
discovered-by: refinement-proof
first-seen: 2026-12-25
reproduction: bugs/repro/RouteOrder.lean
regression: bugs/repro/RouteOrder.lean
---

# Summary

Before the fix, requesting a cached initializer as an export could make
a validated module fail validation after routing. The hosted compiler
refused an accepted, supported program.

## Minimal reproduction

Use the existing `HostedCacheAllocCheck.AllocatingExample`. Its nullary
`nested` declaration allocates a `Leaf` and a `Root`. A second declaration
`caller` invokes `nested` and needs its cache setter. Compile each of the
singleton export lists against that same program.

## Exact commands

From the repository root, run

```sh
mkdir -p .deps/tmp
export TMPDIR="$PWD/.deps/tmp"
export LAKE_CACHE_DIR="$(bash scripts/fir-lake-cache-path.sh)" LAKE_ARTIFACT_CACHE=true LAKE_RESTORE_ARTIFACTS=true
make talos-setup
cd .deps/talos-434/project
lake build FirTalos.HostedCacheAllocCheck FirTalos.Binary.RoutedOrderControl Fir.Wasm.Examples
lake env lean ../../../bugs/repro/RouteOrder.lean
```

## Expected semantics

The hosted backend promises a compiled artifact for each accepted entry
of a supported program, except for a classified size refusal. The runtime table must
cover exactly the operations used by the functions. Its indexed imports
must agree with that table, even when a pass changes first use.

## Behavior before the fix

`CachedExport.route` moves the original allocator to an evaluator appended
after the caller. The wrapper now uses the setter before either allocation.
The runtime operation table keeps the input order.

| Stage | Runtime operation table | First use in functions |
| --- | --- | --- |
| After tail calls | Leaf, Root, setter | Leaf, Root, setter |
| After routing | Leaf, Root, setter | setter, Leaf, Root |

Validation of the routed module returns `.runtimeOperationOrder`.

## Proof or differential evidence

At `87a514b6e` the guards checked module validity, Tier 1 ownership, the
three conditions of `SupportedEntries`, lowerer success, both operation
orders, the exact validation error, and the outcome of hosted compilation.
The hosted compiler accepts `caller` and refuses `nested`. Both
`compileBinaryArtifact` checks succeed. The binary linker collects the
runtime operations again during decrement specialization.

## Semantic impact before the fix

This is executable evidence against `Covers FirTalos.hostedBackend`.
The hosted backend inherits `tooLarge := fun _ => False`. A refinement
conditional on successful adaptation can still hold.

Scalar constants are affected too, and the condition is an ordinary one: the
constant is declared before its caller. With the declarations of
`Binary/ConstantsControl.lean` in the order `objConst, scalarConst, deadConst,
unused, entry`, the hosted compiler accepts the export list `#[entry]` and
refuses every tried list with a constant in it. The binary compiler accepts
them all. `binaryMeetsContract_constants_compiled` takes a hosted artifact as
a premise, so it says nothing about those binaries. The control avoids the
refusal by declaring `entry` first.

## Classification and triage

The router changes first use while retaining the old operation table.
Adaptation rejects the resulting input according to the existing rule.

## Workaround

None for the affected export. Exporting the caller changes the request.

## Upstream tracking

None.

## Resolution and regression

The lowerer still assigns indices in order of first use. The symbolic
validator now checks both directions of operation membership, retaining
the checks on unique import keys and the complete indexed import prefix.
Routing leaves those indices in place. The proof
`FirTalos.RoutedOps.validate_route` establishes that every successful
route preserves symbolic validation. Target validation remains separate.

`RouteOrder.lean` now requires both exports to compile through both
backends, with the same imports before and after routing.
`FirTalos.Binary.RoutedOrderControl` also checks the object and scalar
constants with their declarations before the callers. `Fir.Wasm.Examples`
rejects missing, extra or duplicate operations and mismatched import indices.
