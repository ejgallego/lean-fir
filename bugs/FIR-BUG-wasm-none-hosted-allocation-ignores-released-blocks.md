---
id: FIR-BUG-wasm-none-hosted-allocation-ignores-released-blocks
status: fixed
classification: fir-semantics
lean-toolchain: leanprover/lean4:v4.37.1
lean-revision: 6be762c4573d467cf3159beda61a8e74cc269a36
phase: wasm
pass: none
discovered-by: proof
first-seen: 2026-12-25
reproduction: integration/talos/artifact/resident-recycling-release-client.mjs
regression: integration/talos/FirTalos/HostedSimpleGround.lean
---

# Summary

The emitted allocator gives a released block to the next object of the same
size. The hosted model always allocates at the frontier. After one release the
two runs therefore hold different addresses for the same source object.

## Minimal reproduction

Allocate a box, release it, and allocate another box. The emitted code returns
the same address twice. The hosted model returns 1024 and then 1064.

## Exact commands

```bash
bash integration/talos/artifact/check.sh
```

The client `resident-recycling-release-client.mjs` checks that the emitted
allocator reuses the block.

## Expected semantics

The linking theorem compares the hosted run with the linked run and requires
equal words on both operand stacks. The hosted model must return the addresses
that the emitted allocator returns.

## Actual behavior

`MemoryState.allocate` has no record of released blocks. It moves the frontier
for every allocation.

## Proof or differential evidence

The premise `Operation` of the linking theorem has equal stack words in
`More.values`. No allocating operation can satisfy it after a release of a
block with the same size.

## Semantic impact

The emitted code is right. The linking theorem holds, but its premise cannot be
met for a program that allocates after a release. The hosted model also reports
exhaustion in cases where the emitted code still has a released block.

## Classification and triage

This is a defect of the proof model. The emitted allocator needs reuse: without
it a real render used up the whole Wasm32 address space.

## Workaround

none

## Upstream tracking

none

## Resolution and regression

Fixed. The hosted model has a list of released blocks. `allocateIn` takes the
first block of the exact size, and `releaseOnce` returns blocks in the order of
the emitted release. The general theorem `compiled_meetsContract_hosted` holds
for the model with and without reuse, and the linking theorem `tableContract`
uses the model with reuse.
