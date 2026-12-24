---
id: FIR-BUG-wasm-none-closure-headroom-charge
status: fixed
classification: fir-semantics
lean-toolchain: leanprover/lean4:v4.37.0-rc2
lean-revision: 97c12b4b3a30da846df0acb6ea9bedffa21428ea
phase: wasm
pass: none
discovered-by: proof
first-seen: 2026-12-24
reproduction: Fir/Compiler/Contract.lean
regression: Fir/Compiler/ContractProbes.lean
---

# Summary

`Contract.objectBytes` charges a closure as if its captures were array
elements. Five or more captures exceed that estimate.

## Minimal reproduction

Take five erased captures and a matching five-element descriptor. The old
estimate charges 68 bytes. The Wasm32 closure layout needs 72.

## Exact commands

Run `lake build Fir.Compiler.ContractProbes`.

## Expected semantics

The closure estimate must cover the block constructed by
`ClosureLayout.ofCaptures` for every matching descriptor.

## Actual behavior

At `fb5a9d19d` the estimate was `headerBytes + 4 * xs.size + 16`. The
allocator reserves eight bytes per capture, even for a four-byte word.

## Proof or differential evidence

For `xs.size = 5`, reducing `objectBytes` gives a strict inequality against
`headerBytes + 8 * xs.size`, the minimum required by `SpecHeap.ObjectRel`.

## Semantic impact

`heapBytes` supplies the bound for `SmallRun` and `TargetModel.represents`,
and constrains the growth allowed in `Frugal`. The discrepancy concerns
the accounting of these resource premises. It gives no execution trace
demonstrating a runtime failure.

## Classification and triage

The contract owns the charge. The allocator already uses the correct layout.

## Workaround

None.

## Upstream tracking

None.

## Resolution and regression

Fixed in `b135a968f`. The theorem `objectBytes_closure` proves equality
with `ClosureLayout.ofCaptures` for every descriptor of the right length.
The five-capture regression computes the 72-byte block from that theorem.
The one-mebibyte floor is unchanged.
