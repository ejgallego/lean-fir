---
id: FIR-BUG-wasm-none-excess-closure-arguments
status: fixed
classification: wasm-adapter
lean-toolchain: leanprover/lean4:v4.37.1
lean-revision: 6be762c4573d467cf3159beda61a8e74cc269a36
phase: wasm
pass: none
discovered-by: refinement-proof
first-seen: 2026-12-24
reproduction: integration/talos/FirTalos/HostedClosureExcessCheck.lean
regression: integration/talos/FirTalos/HostedClosureExcessCheck.lean
---

# Summary

The source saves surplus arguments for a second application. The Wasm
closure dispatcher emitted no matching row and reached `unreachable`.
A site now calls a generated apply function in that case.

## Minimal reproduction

Let `fst x y` return `x`. Let the unary function `pap x` return a partial
application of `fst` to `x`. Construct an empty closure for `pap` and apply
it once to the two tagged arguments 2 and 3, using a nonempty `.fvar`.
The executable fixture builds these three declarations and uses the real
hosted compiler, resolver and structured machine.

## Exact commands

```sh
mkdir -p .deps/tmp
export TMPDIR="$PWD/.deps/tmp"
export LAKE_CACHE_DIR="$(bash scripts/fir-lake-cache-path.sh)" LAKE_ARTIFACT_CACHE=true LAKE_RESTORE_ARTIFACTS=true
make talos-setup
cd .deps/talos-434/project
lake build FirTalos.HostedClosureExcessCheck
```

## Expected semantics

At step 5 the source calls `pap` with 2 and saves 3 in an `.apply`
frame. The returned closure receives 3. At step 15 the source terminates
with tagged 2, no external events and the original world.

## Actual behavior

Before the repair, compilation succeeded, and at target step 8 the next
instruction was `unreachable`.

## Proof or differential evidence

In `Fir/Wasm/Lower.lean`, `compileClosureCandidateAt` rejects a row
when the fixed and explicit argument counts add up to more than the
parameter count. `compileClosureCandidatesForTarget` also bounds the
enumeration by the remaining arity. In contrast, `Spec.applyClosure`
uses the first arguments and preserves the rest.

`ClosureTransfer.noExcessRow` rules out every row of the site, including
duplicates. `ClosureTransfer.excess_reaches` derives the source frame, and
that the target reaches the fallback of the site after three steps per
matcher, with the original store. The fixture checks that the target
then returns the result of the source.

## Semantic impact

This blocks extending hosted closure simulation to all successful
source applications. The fixture passes `Spec.checkModule`, but
`Spec.checkTier1Ownership` rejects it with `closure`.
`closureApplicationSafe` in `Fir/Wasm/WellFormed.lean` also requires
enough remaining parameters. This example does not refute the theorem
restricted to accepted entries.

## Classification and triage

Confirmed gap between source execution and the generic Wasm lowering at
FIR revision `6ffc222cb`. The coordinator excluded new lowering work
from Wave 5. A proposed extension must define how surplus values survive
the first call and how the returned closure is dispatched.

## Workaround

None. The existing supported fragment excludes the case.

## Upstream tracking

None.

## Resolution and regression

Fixed by the apply functions. When no row of a site matches, the site calls
`apply_n`. A row of `apply_n` for a closure that takes fewer arguments calls
its target and passes the others to the next apply function. The fixture
expects the source's result from the target. The simulation proof of these steps
is still open.
