---
id: FIR-BUG-wasm-none-binary-open-field-at-external-call
status: fixed
classification: fir-semantics
lean-toolchain: leanprover/lean4:v4.37.1
lean-revision: 78f3e2cfc3289d521a7a045739d9f4d0eea95dca
phase: wasm
pass: none
discovered-by: refinement-proof
first-seen: 2026-12-27
reproduction: bugs/repro/BinaryOpenFieldAtExternalCall.lean
regression: bugs/repro/BinaryOpenFieldAtExternalCall.lean
---

# Summary

`binaryHeapRel` related a heap only through address maps that name live objects
and nothing else. An accepted program can call out while a live object still
points to a released one. No memory was related to that heap, so the laws of the
host said nothing about the call. This is
`FIR-BUG-contract-open-field-at-external-call` again. That repair changed the
hosted model only.

## Minimal reproduction

`def grow (b : Box) (x y : Nat) : Box := { b with n := x + y }`, called with a box
that has no other owner, `y = 0` and a large `x`.

## Exact commands

From `.deps/talos-434/project`, after `make talos-check`:

```sh
lake env lean ../../../bugs/repro/BinaryOpenFieldAtExternalCall.lean
```

## Expected semantics

The laws `OracleRel` and `Frugal` cover every call that an accepted program makes.
The certificate of headroom names a host. Its run says how much memory the
compiled program needs.

## Actual behavior

Lean updates the box in place. It reads the old `n`, releases it, calls `Nat.add`
and then writes the field. At the call the box points to the dead old `n`.

A table of primitives can treat such heaps in its own way. `hostile` is the real
table at every other heap. At such a heap it returns the first argument of
`Nat.add` with one more share, where the real table returns a copy.

## Proof or differential evidence

Proved, with the axioms propext, Classical.choice and Quot.sound:

- `hole_unrelated`: a heap in which a live constructor points to a dead object has
  no address map of live objects only.
- `hostile`: a complete `Primitives`, with its laws.
- `hostile_hosts` and `old_headroom`: a target host of the real table is a frugal
  host of `hostile` too. The old certificate of headroom held if the run of
  `hostile` was small.

Computed: the checker accepts `grow`, the binary compiles, and `Nat.add` is called
at such a heap. The input has 600149 bytes. The run of the real table needs
1200197 bytes, that of `hostile` 600149. The limit `floorBytes` is 1048576. The run
of `hostile` was computed with a small function that does the same at this call.

Argued, not proved: the binary runs out of memory when the start leaves less room
than the copy needs. The old certificate allowed such a start.

## Semantic impact

- The clause on headroom was false for a table with an allocating `Nat.add`, by the
  argument above. The proved contracts are not affected. They cover primitives that
  allocate nothing.
- With a public host the first clause was affected too. Its law did not cover the
  call.

The compiled code is right.

## Classification and triage

A defect of FIR's statement. The condition on released objects belongs to the
arguments of a request, where `LiveArgs` has it.

## Workaround

None is needed after the repair.

## Upstream tracking

None. Lean is not involved.

## Resolution and regression

Fixed in the relation of the binary model, in the commit that adds this card.
`BinaryBlocks` uses `HeapRel` itself, as the hosted model does.
`FirTalos/Binary/BinaryLiveMap.lean` compares the two relations. The legal inputs
(`live_legal`), the related starts (`live_start`) and the related results
(`live_result`) are the same. Only the host laws cover more heaps. The reproduction
states the old certificate with `liveBinaryHeapRel`.
