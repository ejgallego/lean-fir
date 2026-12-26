---
id: FIR-BUG-wasm-none-warm-cache-returned-list
status: fixed
classification: fir-semantics
lean-toolchain: leanprover/lean4:v4.37.1
lean-revision: 6be762c4573d467cf3159beda61a8e74cc269a36
phase: wasm
pass: none
discovered-by: proof
first-seen: 2026-12-26
reproduction: bugs/repro/BinaryPrunedCache.lean
regression: bugs/repro/BinaryPrunedCache.lean
---

# Summary

The hosted and binary models can return different cache lists after the
linker drops a constant. The old equality in `LinkedResult.caches` and
`ObserverView.caches` prevented the warm-start proof for such instances.

## Minimal reproduction

Declare constants `[A, B]`. Retain only `B` in the binary. Install
`[(A, v), (B, w)]`, then read both stores before the first call. Repeat
with `[(A, v), (A, v'), (B, w)]`. Both installers pick the first value of
a name. These examples concern the model functions and their proof
obligations. They require no particular compiler output.

## Exact commands

From the repository root with the project Lake cache environment set, run

```sh
make talos-setup
lake -d .deps/talos-434/project build FirTalos.Binary.SlotsStart
lake -d .deps/talos-434/project env lean "$PWD/bugs/repro/BinaryPrunedCache.lean"
lake -d .deps/talos-434/project env lean "$PWD/bugs/repro/BinaryModelWarmCache.lean"
```

## Expected semantics

Each filled slot returns its value in slot order. The instance with just
slot `B` returns `[(B, w)]` in both cases. The next call can use that cache.

## Actual behavior

Previously the hosted projection returned `[(A, v), (B, w)]`. The binary
appended all caller entries without a slot to its filled slots. It returned
`[(B, w), (A, v)]` in the first case and `[(B, w), (A, v), (A, v')]` in the
second. The latter even differs in length from the hosted projection.

## Proof or differential evidence

`readInstance` reads declared constants and preserves undeclared input
entries. The old `returnedCaches` used the shorter list of binary slots for
the same filtering step. `BinaryPrunedCache.lean` checks the binary readback
for arbitrary concrete values after the repair, including an unfilled slot,
repeated names and a second installation.

## Semantic impact

`LegalInput.entrySlot` concerns the requested entry. Other cache names can
refer to dropped constants. The public `ResultRel` allows a witness runtime
whose globals match the actual returned caches in their exact order.

## Classification and triage

The discrepancy is in the FIR binary model and its linking proof. The
emitted Wasm does not store the dropped slots.

## Workaround

None required for callers. Restricting input caches to surviving slots
would narrow the legal input domain.

## Upstream tracking

Local FIR issue. No upstream dependency.

## Resolution and regression

The binary reads only its filled slots. The internal link proves that
each returned cache occurs in the hosted result. `LinkedResult.resultRel`
chooses the corresponding globals and proves the original ordered
`CachesRel`, ownership and genuineness. `binaryRuns_slotted` supplies
the premise for `ResultRel.legalNext` for every terminating run.

The warm `HostedStoreRel` proof uses this projection in
`returnedCaches_readInstance` without a premise on the caches of the caller.
At `3098c5657`, `hostedEntry_binaryRuns_all_warm` consumes that result.
The compiled warm refinement and headroom theorems passed the full build.
The regression above and `BinaryModelWarmCache.lean` cover
slot readback and repeated execution independently.
