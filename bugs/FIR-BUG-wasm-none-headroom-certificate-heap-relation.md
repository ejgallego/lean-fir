---
id: FIR-BUG-wasm-none-headroom-certificate-heap-relation
status: fixed
classification: fir-semantics
lean-toolchain: leanprover/lean4:v4.37.1
lean-revision: 78f3e2cfc3289d521a7a045739d9f4d0eea95dca
phase: wasm
pass: none
discovered-by: refinement-proof
first-seen: 2026-12-28
reproduction: bugs/repro/HeadroomCertificateRelation.lean
regression: bugs/repro/HeadroomCertificateRelation.lean
---

# Summary

The contract of the binary asked the laws of the host in the states of
`binaryHeapRel`. The host that allocates in released blocks does not satisfy them
there. So no certificate of headroom existed for a program that declares `Nat.add`,
and the clause on headroom said nothing about it.

## Minimal reproduction

Any accepted program with private scalar imports that declares `Nat.add` as the
compiler does.

## Exact commands

From `.deps/talos-434/project`, after `make talos-check`:

```sh
lake env lean ../../../bugs/repro/HeadroomCertificateRelation.lean
```

## Expected semantics

The host of the table of primitives satisfies `OracleRel` and `Frugal`, so a small
run gives a certificate of headroom.

## Actual behavior

`OracleRel` fails for every source host, for two independent reasons:

- `binaryHeapRel` says nothing about the list `mem.released`. The list can name the
  block of a live number. The host allocates there and overwrites the number.
- `binaryHeapRel` wants the frontier below `2^32`. The host may fill the memory to
  the last byte, and that reply is not related.

## Proof or differential evidence

Proved, with the axioms propext, Classical.choice and Quot.sound:

- `no_host`: the first reason. The source host has to be admissible.
- `no_host_end`: the second reason, for artifacts with room above the report range.
  It holds for every source host.

Both are about `tableHostIn`, the host that allocates as the emitted code does.

## Semantic impact

- `FitsHeadroom` was false for such programs, and the clause on headroom was empty.
- `Correct` asks for the same laws, so it said nothing about these hosts.
- The proved contracts are not affected. They cover primitives that allocate
  nothing, and there the host returns the memory that it got.

The compiled code is right.

## Classification and triage

A defect of FIR's statement. One relation served the starts and results of the
binary and the laws of the host.

## Workaround

None is needed after the repair.

## Upstream tracking

None. Lean is not involved.

## Resolution and regression

Fixed in the commit that adds this card. `TargetModel` has a field `HostRel` for the
states in which the laws of the host are asked. The hosted model uses its
`HeapRel`. The binary model uses `MemRel true`, the relation that the hosted run
keeps. `Served.certificate` proves the laws for every program that a table of
helpers covers.

The two relations are incomparable. `binaryHeapRel` accepts any list of released
blocks, and `HostRel` accepts any bytes in the free lists in memory (`ones_related`).

A binary with imports would need more. The host would run on the memory of the
binary, and its reply would have to keep the free lists, the frontier below `2^32`
and the live objects above the report range. It would also have to keep the bytes of
the report range, and `binaryHeapRel` never asked for that. Today a linked binary has no
imports, and `Correct` leaves programs with public imports out
(`binary_no_public`).
