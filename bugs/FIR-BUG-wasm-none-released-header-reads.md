---
id: FIR-BUG-wasm-none-released-header-reads
status: fixed
classification: fir-semantics
lean-toolchain: leanprover/lean4:v4.37.1
lean-revision: 6be762c4573d467cf3159beda61a8e74cc269a36
phase: wasm
pass: none
discovered-by: refinement-proof
first-seen: 2026-12-25
reproduction: bugs/repro/ReleasedHeaderRead.lean
regression: bugs/repro/ReleasedHeaderRead.lean
---

# Summary

The hosted memory and the linked memory give different answers when a
runtime operation reads an address inside a released block. The linked
allocator keeps the link of its free list in the first payload word of the
block. The hosted model leaves the old bytes there. A linking theorem that
compares the two for every address is therefore false.

## Minimal reproduction

A block of 72 bytes at 1024 is released. Its old payload, from 1056 on,
has the bytes of a live header. String contents can have this form. The
host answers `isShared` for address 1056 from the old bytes. After the
allocator writes its link at 1056, the same read fails.

## Exact commands

From the repository root, run

```sh
lake build Fir.Wasm.Concrete.Runtime
lake env lean bugs/repro/ReleasedHeaderRead.lean
```

## Expected semantics

The operations receive references to live objects. No premise of the
linking theorem may ask about the other addresses.

## Actual behavior

The planned premise quantified over all pairs of related stores and all
arguments. The reproduction satisfies it on the hosted side and has no
matching run on the linked side.

## Proof or differential evidence

The two `#guard_msgs` checks show `some 0` for the hosted memory and
`none` for the linked memory. The memories differ in one link word.

## Semantic impact

Compiled programs are not affected. In the general simulation each argument
of a runtime operation is related to a source value, and the source step
succeeds only if the object is live. An arbitrary read has no such
evidence. The impact is on the proof: the premise could not be proved.

## Classification and triage

An error in the specification of the hosted interface. The compiler and
the resident helpers are correct as they are.

## Workaround

None is needed for programs.

## Upstream tracking

None. The interface belongs to FIR.

## Resolution and regression

The hosts of the reusing model take a guard (`FirTalos.Concrete.CallGuard`).
A guard may refuse a call only if no related source heap makes the same
step. The general simulation shows that it makes justified calls only, so
it holds for every guard. Linking uses the strict guard, and each helper
proof may then assume a live argument. `Mirrors.heapRel` shows that both
memories represent the same source heap. The reproduction stays as the
regression for the unguarded read.
