---
id: FIR-BUG-wasm-none-closure-matches-guard-and-globals
status: fixed
classification: fir-semantics
lean-toolchain: leanprover/lean4:v4.37.1
lean-revision: 6be762c4573d467cf3159beda61a8e74cc269a36
phase: wasm
pass: none
discovered-by: proof
first-seen: 2026-12-25
reproduction: integration/talos/FirTalos/Binary/HostedClosureMatches.lean
regression: integration/talos/FirTalos/Binary/JointTheorem.lean
---

# Summary

On `bc9f93538`, `Linking.Operation` for `.closureMatches fn arity fixed` on
`HostedStoreRel` under `CallGuard.strict.wrap` is falsified independently of D6
by two missing proof-boundary invariants: (1) `Hosting.Fine` is vacuous (`True`)
for `.closureMatches`, admitting calls to released free-list link words, and
(2) `HostedStoreRel` does not track or separate the resident closure-application
globals `(objGlobal, remGlobal)`.

## Minimal reproduction

See the two concrete counterexample theorems in
`integration/talos/FirTalos/Binary/HostedClosureMatches.lean`:

1. `FirTalos.Linking.hostedStoreRel_closureMatches_unjustified_mismatch_rejected`
2. `FirTalos.Linking.hostedStoreRel_closureMatches_dirtyGlobal_traps`

## Exact commands

From the repository root, after `make talos-setup`:

```sh
export LAKE_CACHE_DIR="$(bash "$(git rev-parse --show-toplevel)/scripts/fir-lake-cache-path.sh")" LAKE_ARTIFACT_CACHE=true LAKE_RESTORE_ARTIFACTS=true
lake -d .deps/talos-434/project build FirTalos.Binary.HostedClosureMatches
```

## Expected semantics

Every call accepted by `CallGuard.strict.wrap (.closureMatches fn arity fixed)
(closureMatchesFn fn arity fixed)` on a `HostedStoreRel`-related store pair
`(a, b)` must correspond to a matching step of the linked resident helper
`closureMatchFunction` (and `takeClosureApplicationFunction` on matches):

1. `Hosting.Fine` for `.closureMatches` should restrict accepted arguments to
   live source closures in the `MemRel`-related heap with matching
   `closureDispatch` / `closureDescriptors` tables (`ClosureFine`), so no
   accepted call reads outside `Own start released` (such as a released block's
   free-list link word).
2. `HostedStoreRel` should require the resident closure-application globals
   `(objGlobal, remGlobal)` to be idle (`b.globals.globals[objGlobal]? = some (.i32 0)`,
   `remGlobal` in bounds) when `a.host.closureApplication? = none`, and disjoint
   from each other, the heap frontier `g`, and every mapped source global
   `T.global i` (`ClosureGlobalsIdle`).

## Actual behavior

1. **Vacuous `Hosting.Fine` (`integration/talos/FirTalos/Hosting.lean`):**
   `Hosting.Fine _ _ _ _ _ (.closureMatches ..) = True`, so
   `Hosting.Justified (.closureMatches fn arity fixed) a args` holds whenever
   any `MemRel true` witness exists, even for an argument pointing at the
   free-list link word `66600 = 66568 + 32` inside a released block
   `⟨66568, 72⟩` excluded from `Own 66568 [blk]`. On that witness, the host
   sees a closure header at `66600` in `a.host.runtime.heap` and returns
   `.Return [.i32 0] (clearFailure a)` (a mismatch!), while the linked Wasm
   memory holds the free-list link `b.mem.read32 66600 = 0 ≠ ObjectKind.closure.code`,
   causing emitted `closureMatchFunction` to trap on `.unreachable`.
2. **Untracked closure-application globals (`integration/talos/FirTalos/Binary/HostedStoreRel.lean`):**
   Even on a live, persistent, matching closure with zero released blocks,
   `HostedStoreRel` imposes no constraint on `b.globals.globals[objGlobal]?`.
   When `b.globals.globals[objGlobal]? = some (.i32 1)`, `closureMatchesFn`
   succeeds with `.Return [.i32 1] a'`, while emitted
   `takeClosureApplicationFunction` checks `global.get objGlobal == 0` and traps
   on `.unreachable`.

## Proof or differential evidence

Both obstructions are formally proved in
`integration/talos/FirTalos/Binary/HostedClosureMatches.lean` (base `bc9f93538`,
zero `sorry`, standard axioms `{propext, Classical.choice, Quot.sound}`):

- `FirTalos.Linking.hostedStoreRel_closureMatches_unjustified_mismatch_rejected`:
  constructs concrete `(a, b)` satisfying `HostedStoreRel` and
  `Hosting.Justified (.closureMatches `f 2 1) a [.i32 66600]` where
  `(CallGuard.strict.wrap (.closureMatches `f 2 1) (closureMatchesFn `f 2 1)).invoke a [.i32 66600] = .Return [.i32 0] (clearFailure a)`
  while `b.mem.read32 (UInt32.ofNat 66600) ≠ ObjectKind.closure.code`.
- `FirTalos.Linking.hostedStoreRel_closureMatches_dirtyGlobal_traps`:
  constructs concrete `(a, b, a')` satisfying `HostedStoreRel` on a live
  persistent closure where `(closureMatchesFn `f 1 0).invoke a [.i32 66568] = .Return [.i32 1] a'`
  while `b.globals.globals[1]? = some (.i32 1)`.

Pointwise transport (`closureMatches_hostedStoreRel_mismatch_return`,
`closureMatches_hostedStoreRel_mismatch_or_persistent_return`,
`closureMatches_hostedStoreRel_mismatch_or_persistent_walk`, and
`closureMatches_hostedStoreRel_trap_not_exhausted`) and a concrete non-vacuity
witness (`closureMatches_hostedStoreRel_persistent_match_nonvacuous`) in the
same file verify that adding `ClosureFine` and `ClosureGlobalsIdle` suffices for
all mismatches and all persistent matches.

## Semantic impact

Blocks any unconditional `Linking.Operation` instance for `.closureMatches` on
`HostedStoreRel` (even for mismatch-only or persistent-only closures) until
`Hosting.Fine` is strengthened with `ClosureFine` and `HostedStoreRel` tracks
`ClosureGlobalsIdle` (and active closure-application globals).

## Progress

The first gap is closed on branch `phase2/closure-guard` (base `688b4b0a1`).
`Hosting.Fine` for `.closureMatches` now requires a live source closure behind
the argument and the dispatch and descriptor tables of the module. For
`.closureProj` it requires the application in progress at the argument, the
captures that the source holds for it, and a successful read; it does not
require a live closure, because a match on an exclusive closure has already
released it. The control
`hostedStoreRel_closureMatches_unjustified_mismatch_rejected` uses the stores
of the old counterexample and shows that no related source heap justifies the
call at `66600`, that the strict guard refuses it, and that the host function
alone would still return the mismatch that the emitted helper cannot follow.
`closureJustified_of_justified` relates the new clause to `ClosureFine`.

The clauses were later made stronger. A justified match also needs that no
projection is pending and that the source can take the captures, and a
justified projection needs a pending one. Without this, a justified call could
trap on the reusing host. The reusing host now counts the pending projections in
`closureRemaining`, as the second global of the emitted helpers does. No
relation between the two is stated yet.

The text above describes the state before this change where it speaks of the
first gap. The second gap, the closure-application globals in
`HostedStoreRel`, is open: `hostedStoreRel_closureMatches_dirtyGlobal_traps`
is unchanged. The card therefore stays `confirmed`.

2026-12-31: the fix of `FIR-BUG-wasm-none-32-byte-freed-blocks-not-reused` moved
the free-list link to the last header word, so the host and linked memories now
agree at `66600`. The control keeps its first four claims and drops the claim
that the linked word there is not a closure code.

## Classification and triage

W6 proof-boundary invariant gaps in `integration/talos/FirTalos/Hosting.lean`
(`Fine` for `.closureMatches`) and
`integration/talos/FirTalos/Binary/HostedStoreRel.lean` (closure-application
globals). Routed to W6.

## Workaround

none

## Upstream tracking

none

## Resolution and regression

Fixed for the final binary. The [joint closure entry](../integration/talos/FirTalos/Binary/ClosureEntry.lean)
tracks both globals through the match and the projections, for shared, exclusive
and persistent closures. `tableContract` composes this entry through all calls of
a program. `HostedStoreRel` alone still does not constrain the globals, and
`hostedStoreRel_closureMatches_dirtyGlobal_traps` keeps that counterexample.
