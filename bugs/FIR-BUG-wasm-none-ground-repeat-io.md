---
id: FIR-BUG-wasm-none-ground-repeat-io
status: fixed
classification: fir-semantics
lean-toolchain: leanprover/lean4:v4.37.1
lean-revision: 6be762c4573d467cf3159beda61a8e74cc269a36
phase: wasm
pass: none
discovered-by: refinement-proof
first-seen: 2026-12-25
reproduction: bugs/repro/GroundRepeatIO.lean
regression: bugs/repro/GroundRepeatIO.lean
---

# Summary

Before the fix, an ownership-checked program could call a ground constant twice and observe
two public imports in the source and only one in the hosted target. The
final worlds differ even if an observer suppresses every event.

## Minimal reproduction

`main` makes two nullary calls to `constant`, returning the second UInt64.
The body of `constant` calls a public echo import with the number 90.
The import returns 90 and advances the world by one. Both instances start
at world zero with empty caches. The same program is checked twice, with
only the classification of `constant` changed.

## Exact commands

From the repository root, run

```sh
mkdir -p .deps/tmp
export TMPDIR="$PWD/.deps/tmp"
export LAKE_CACHE_DIR="$(bash scripts/fir-lake-cache-path.sh)" LAKE_ARTIFACT_CACHE=true LAKE_RESTORE_ARTIFACTS=true
make talos-setup
cd .deps/talos-434/project
lake build FirTalos.HostedExternalVisibility
lake env lean ../../../bugs/repro/GroundRepeatIO.lean
```

## Expected semantics

At `31715269b`, `Spec.invoke` enters a `simpleGround` body on each call. Returning through
`.ground` persists the result and leaves the global table unchanged.
A `closedLazy` return fills a cache and the next call reads it.

## Actual behavior

`cachedDeclarationNames` collects nullary references without consulting
metadata. `compileLetValue` reads or fills a slot for either classification.
The second target call skips the import. The exported entry is `main`, so
this happens inside the function, independently of export routing.

## Proof or differential evidence

At `31715269b`, both executable checks pass. Each runs the Tier 1 ownership
checker, hosted compiler, export lookup, resolver and instance initialization
and checks both terminating executions and the target cache contents.

| Classification | Source public calls | Target calls | Source world | Target world |
| --- | ---: | ---: | ---: | ---: |
| `simpleGround` | 2 | 1 | 2 | 1 |
| `closedLazy` | 1 | 1 | 1 | 1 |

## Semantic impact

The general simulation cannot restore the same trace and world after these
calls. Exact cache agreement with the executing source globals already fails
on the first ground publication. `ResultRel` allows a different representative
heap, but a successful behavioral refinement still requires equal worlds.

## Classification and triage

`Module.validDecl` admits the nullary metadata and the Tier 1 checker
accepts the effectful body. The compiler sees the impure program without
this metadata. A guarantee of safe sharing would need evidence at the
classification boundary or a change to the compilation input.

## Workaround

None needed after the fix.

## Upstream tracking

Lean v4.37.1, `Lean/Compiler/LCNF/SimpleGroundExpr.lean`, lines 353–355
and 411–416, checks the expression before assigning this classification.
The echo call does not pass that test. The example exercises the wider
domain admitted by FIR's `Module.ofProgram` and `checkTier1Ownership`.

## Resolution and regression

Fixed in the source semantics. `Spec.invoke` treats a ground constant like a lazy
one: the first use evaluates the body and makes the result permanent, later uses read
the global. Lean stores ground data once and shares it, so this is also closer to Lean.
The maintainer approved the change, as relayed by the integration owner on 2026-12-26.

One difference from Lean remains. Lean evaluates nothing at run time. A body with
effects can only be marked ground by metadata that Lean would not produce, and source
and target then both run it once.

The fixture checks two internal calls (one public call and world 1 on both sides) and
an exported constant without a cache slot, called twice on one instance. The target
evaluates that one at each call. `LegalInput.entrySlot` asks for an empty source
global there, and `ResultRel` allows the runtime before the global was filled. A
second source call that keeps the exact final runtime reads the global instead, which
the contract of a single call does not cover.

The premise `noGround` has been removed from the hosted and binary contract theorems.
