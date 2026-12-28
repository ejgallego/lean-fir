---
id: FIR-BUG-contract-binary-heap-leaf-exact-fit
status: confirmed
classification: fir-semantics
lean-toolchain: leanprover/lean4:v4.37.1
lean-revision: 6be762c4573d467cf3159beda61a8e74cc269a36
phase: wasm
pass: none
discovered-by: proof
first-seen: 2026-12-28
reproduction: bugs/repro/NatHeadroomBinary.lean
regression: bugs/repro/NatHeadroomBinary.lean
---

# Summary

The generic leaf host cannot witness `Hosts` for the private power example
under the binary heap relation. Its allocator permits a cursor at 2³².
The binary relation requires a cursor strictly below 2³² whenever the
report region leaves space for the source budget.

## Minimal reproduction

Use a `Nat.pow` request for tagged values 2 and 33. At a cursor 40 bytes
below 2³² the answer occupies exactly the remaining space.

## Exact commands

```sh
rg -n 'def answer|wordModulus - s.heapCursor' Fir/Compiler/PrimitiveHost.lean
rg -n 'wordModulus < requestedEnd' Fir/Wasm/Concrete/Memory.lean
rg -n 'mem.heapCursor < wordModulus' integration/talos/FirTalos/Binary/BinaryModel.lean
```

## Expected semantics

`OracleRel` requires each successful response to leave a related heap.
The law quantifies over all related requests, including those outside
the sufficient-headroom bound.

## Actual behavior

The leaf allocator can advance the abstract cursor to the end of the
address space. A Wasm32 frontier cannot hold that value.

## Proof or differential evidence

[`exact_fit_not_related`](repro/NatHeadroomBinary.lean) constructs an empty
related heap at the aligned cursor 2³² − 40. It checks a well-formed,
typed request with live arguments and related tagged words. The source
and the leaf host succeed. The host spends 40 bytes and the new state
cannot satisfy `binaryHeapRel` for any address map. This argument assumes
room for the report region and source budget below the starting cursor.

Run the Lean commands in the [arithmetic reproduction](FIR-BUG-wasm-none-nat-mul-div-mod-pow-headroom-storeview-mismatch.md#exact-commands)
to check the proof.

## Semantic impact

The existing `scalar_hosts` theorem is for `SpecHeap.HeapRel`. The stronger
binary relation has further obligations. No general compiler failure follows
from the unsuitability of a particular host.

## Classification and triage

This is an obstruction to instantiating the host laws in `binaryHeapRel`.
The contract asks them in `binaryHostRel` (`TargetModel.HostRel`), which
admits a frontier at 2³². The
arithmetic helper's own scratch allocations are a separate issue.

## Workaround

[`NatHost.host`](../integration/talos/FirTalos/Binary/NatHost.lean) pads
a partial final page with zeros and checks the cursor after the leaf
call. It signals exhaustion if a successful allocation would leave an
unrepresentable cursor. A heap natural costs strictly less than its
source charge, so this refusal cannot deny a funded allocation.

## Upstream tracking

None.

## Resolution and regression

The regression still proves the obstruction for the generic leaf host.
`NatHost.hosts` and `NatHost.frugal` discharge both laws for modules whose
well-formed requests are all private binary natural operations, provided
the linked report and the source floor fit. Both are laws in `binaryHeapRel`.

In `binaryHostRel`, `NatHost.hosts_in` and `NatHost.frugal_in` prove the laws
for `leafHostIn`, which allocates in released blocks and has no cursor check.
The [arithmetic replays](repro/NatHeadroomReplay.lean) use these two.
