---
id: FIR-BUG-wasm-none-hosted-atomic-globals
status: fixed
classification: wasm-adapter
lean-toolchain: leanprover/lean4:v4.37.1
lean-revision: 1171675da0d161b2135a44d734b1e8724e6bb576
phase: wasm
pass: none
discovered-by: refinement-proof
first-seen: 2026-12-24
reproduction: integration/talos/FirTalos/HostedTrace.lean
regression: integration/talos/FirTalos/HostedTrace.lean
---

# Summary

`FirTalos.HostedTrace.hostedAtomic` omitted `.globalGet` and `.globalSet`,
causing the structured hosted machine (`returnMachine`) to go wrong on step 1
of every adapted `CachedExport.loadBody` cache guard (both warm and cold
slots).

## Minimal reproduction

Lower any cached export with `Fir.Wasm.Emit.CachedExport.loadBody`, adapt it,
and step `returnMachine` once from the initial `.globalGet` flag load. Before
the fix, `hostedAtomic (.globalGet _)` evaluated to `false` and `returnMachine`
returned `.goesWrong` immediately.

## Exact commands

```sh
make talos-check
```

## Expected semantics

`.globalGet` and `.globalSet` are ordinary atomic Wasm instructions that only
touch the operand stack and Wasm globals while preserving `store.host` (and
therefore trace and world). `hostedAtomic` should accept both so `returnMachine`
executes `CachedExport.loadBody` via Talos `Wasm.execOne`.

## Actual behavior

Before the fix, `hostedAtomic` only accepted `.localGet`, `.localSet`,
`.const`, `.constI64`, `.eq`, `.eqI64`, and `.unreachable`, rejecting
`.globalGet` and `.globalSet`.

## Proof or differential evidence

`execOne_hostedAtomic_preserves_host` in
`integration/talos/FirTalos/HostedTrace.lean` proves that `.globalGet` and
`.globalSet` preserve `store.host` under `Wasm.execOne`, preserving
`hostedAtomic_observation` and all downstream hosted trace theorems.

## Semantic impact

Blocked hosted lazy-cache simulation proofs over adapted `CachedExport`
modules. Did not affect emitted `.wasm` binaries or raw `Wasm.run`.

## Classification and triage

Hosted machine atomic-instruction classifier omission in `HostedTrace.lean`.

## Workaround

none

## Upstream tracking

none

## Resolution and regression

Fixed. Added `.globalGet _` and `.globalSet _` to
`FirTalos.HostedTrace.hostedAtomic` and proved host preservation in
`execOne_hostedAtomic_preserves_host`, verified by `make talos-check`.
