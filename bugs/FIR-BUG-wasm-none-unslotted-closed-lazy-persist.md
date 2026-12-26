---
id: FIR-BUG-wasm-none-unslotted-closed-lazy-persist
status: fixed
classification: wasm-adapter
lean-toolchain: leanprover/lean4:v4.37.1
lean-revision: 6be762c4573d467cf3159beda61a8e74cc269a36
phase: wasm
pass: none
discovered-by: proof
first-seen: 2026-12-25
reproduction: integration/talos/FirTalos/HostedProtocolCold.lean
regression: integration/talos/FirTalos/HostedUnslottedLazy.lean
---

# Summary

An exported nullary `closedLazy` heap-returning declaration that is never called
internally receives no Wasm cache slot (`entry ∉ instanceSlots`), so the target
returns a non-persistent object (`rc = 1`) while `Spec.step` persists it
(`rc = 0`), violating `GeneralStepOutcome.topReturn`'s exact-`finalRt` `MemRel`
requirement even though `Contract.ResultRel` holds via `Same`.

## Minimal reproduction

Any Tier-1 `Accepted` program exporting a nullary heap-allocating `closedLazy`
declaration `entry` (for example a string or constructor constant) that has no
internal call site in any declaration body of `mod.program.decls`.

## Exact commands

Inspect the `slotted : entry ∈ instanceSlots art.artifact` premise in
`integration/talos/FirTalos/HostedProtocolCold.lean` (`protocol_cold_simulation`)
and the exact-runtime `topReturn` constructor in
`integration/talos/FirTalos/HostedGeneralSimulation.lean`:

```sh
git grep -n "slotted : entry ∈ instanceSlots" integration/talos/FirTalos/HostedProtocolCold.lean
git grep -n "def cachedDeclarationNames" Fir/Wasm/Lower.lean
```

## Expected semantics

Per `Fir/Compiler/Contract.lean` (`LegalInput.entrySlot` lines 281–283 and
`ResultRel` lines 286–297), a constant without a cache slot is evaluated at
every call, and `ResultRel` permits the target to end in a `Same`-equivalent
runtime `rt` (whose heap need not equal `s.final.heap` verbatim as long as the
contents are `Same`, reference counts are exact for the host's shares and the
result, and caches in `instanceSlots` are genuine).

## Actual behavior

1. `Fir.Wasm.Lower.cachedDeclarationNames` (`Fir/Wasm/Lower.lean:474-478`)
   collects only nullary constants called inside some declaration body, so an
   unreferenced exported `closedLazy` constant `entry` is omitted from
   `m.initializers` and `instanceSlots art.artifact`.
2. `CachedExport.route` therefore installs no cache wrapper (`guards = []`),
   and the target evaluates the body directly without invoking `cacheSet` /
   `markPersistent`, leaving the returned heap object with `rc = 1`.
3. Meanwhile `Spec.step` (`Fir/LeanIR/Spec/Step.lean:415,426-428,488`) pushes
   `Spec.Frame.cache entry` on every cold `closedLazy` call and executes
   `Spec.persistAt` on return, setting `rc = 0` in `s.final.heap`.
4. `HostedGeneralSimulation.GeneralStepOutcome.topReturn`
   (`integration/talos/FirTalos/HostedGeneralSimulation.lean:648-664`) requires
   `MemRel reuse tables finalRt.heap finalStore.host.runtime.heap am'` against
   the exact `Spec.atTime` state `finalRt`, rejecting the `rc = 1` vs `rc = 0`
   target heap even though `Contract.ResultRel` is satisfied by the pre-persist
   `Same`-equivalent runtime.

## Proof or differential evidence

Constructing `protocol_cold_simulation` in
`integration/talos/FirTalos/HostedProtocolCold.lean` proves full simulation for
every slotted `closedLazy` export (`entry ∈ instanceSlots art.artifact`) via
`GeneralFrameV2.cacheTop`, which calls `cacheSet` / `markPersistent` and
matches `Spec.persistAt`. For `entry ∉ instanceSlots art.artifact`, the
compiled Wasm never calls `cacheSet`, so `MemRel` against `finalRt.heap` fails
on any heap-returning export (rc 1 vs rc 0).

## Semantic impact

The compiler contract `Contract.ResultRel` itself is NOT falsified (the
pre-persist runtime witnesses `ResultRel` via `Same`), but
`HostedProtocolCold.protocol_cold_simulation` and
`HostedProtocolColdFits.compiled_meetsContract_of_closedLazy_cold_closed` must
currently retain the `slotted : entry ∈ instanceSlots art.artifact` premise
until either `GeneralStepOutcome.topReturn` generalizes to a `Same`-equivalent
target runtime (matching `Contract.ResultRel`) or unreferenced exported
`closedLazy` declarations are handled via a dedicated unslotted return rule.

## Classification and triage

Proof-layer invariant gap (`wasm-adapter` / `FirTalos` simulation boundary) in
`integration/talos/FirTalos/HostedGeneralSimulation.lean` (`topReturn`), not a
miscompilation against `Contract.ResultRel`.

## Workaround

`HostedProtocolCold.protocol_cold_simulation` and
`HostedProtocolColdFits.compiled_meetsContract_of_closedLazy_cold_closed` carry
the explicit `slotted : entry ∈ instanceSlots art.artifact` hypothesis.

## Upstream tracking

none

## Resolution and regression

Fixed in `integration/talos/FirTalos/HostedGeneralSimulation.lean` and
`integration/talos/FirTalos/HostedUnslottedLazy.lean`:

- Added `UnslottedTopReturnOutcome`, `OpenStepCore`,
  `general_step_with_customReturn`, `owned_cacheReturn_of_accepted`,
  `general_refines_artifact_with_step`, and `general_noExhaustion_with_step`
  to `HostedGeneralSimulation.lean` (100% backwards-compatible with existing
  `GeneralStepOutcome` and `OpenStepObligations`).
- Proved `persistAt_preserves_content` and `same_of_persistAt`, showing that
  the pre-persist target runtime (`rc = 1`) is `Same`-equivalent to the
  persisted source runtime (`rc = 0`) on the return value and every host root.
- Proved `compiled_meetsContract_of_closedLazy_unslotted` for every unslotted
  nullary `closedLazy` export (void or non-void, both `Hosting` modes,
  including self-tail rewrites) and `compiled_meetsContract_of_all_nonGround`,
  eliminating both `(art.abi : HostedAbi).results ≠ []` and
  `entry ∈ instanceSlots art.artifact`.
