---
id: FIR-BUG-wasm-none-binary-model-exhaustion
status: fixed
classification: fir-semantics
lean-toolchain: leanprover/lean4:v4.37.1
lean-revision: 78f3e2cfc3289d521a7a045739d9f4d0eea95dca
phase: wasm
pass: none
discovered-by: refinement-proof
first-seen: 2026-12-25
reproduction: bugs/repro/BinaryModelExhaustion.lean
regression: bugs/repro/BinaryModelExhaustion.lean
---

# Summary

`binaryModel` read two kinds of legal runs as behaviors that no source run
allows, so `Contract.Correct binaryModel prims` was false as stated:

1. A run that uses up its memory is read as `goesWrong`. The model can now read a
   mark that the emitted code does not write yet.
2. A run that never ends was read with an empty trace, even if it reported a
   panic. This is repaired.

The programs proved so far do not allocate and do not report, so their proofs
are not affected.

## Minimal reproduction

`fun x y => (x, y)`, compiled to bytes and accepted by the ownership checker. The
next free address is 8 bytes below 4 GiB. The source returns a pair. The bytes
trap in the allocator, and `trappedBehavior` answers `goesWrong`.

## Exact commands

From `.deps/talos-434/project`, after `make talos-check`:

```sh
lake env lean ../../../bugs/repro/BinaryModelExhaustion.lean
```

## Expected semantics

`Behavior.Refines` accepts a target that runs out of memory only as `exhausted`,
with a `ValidCut`. `ArtifactRefines` asks for this on every legal start, not only
on small runs. A silent divergence must keep the panics reported before it.

## Actual behavior

- The emitted allocator ends with `unreachable`, as every other check in the
  helpers does, and leaves nothing that tells the two apart.
- Before the repair, `moduleRuns` used `Wasm.run`, which returns no store when its
  fuel ends. So it could not see the report of a run without an end, and used
  `#[]`. It also read a run that reports forever as silent.

## Proof or differential evidence

The reproduction proves that a trap without the mark is read as `goesWrong`, and
that this never refines a source run that returns. It also runs the compiled pair. The full
heap in that run is built by hand: 65536 pages, and the frontier set with the
module's own `fir_heap_set_frontier`. The existence of a legal start with that
heap is argued from `binaryHeapRel`, and not proved.

## Semantic impact

None on compiled programs. The top-level theorem cannot be proved for the binary
model before the model changes.

## Classification and triage

A defect of the target model, and one piece of missing information in the emitted
code. The repair has two parts. The first is done, the second is open.

1. Done, in `FirTalos/Binary/Endless.lean` and `BinaryModel.lean`: `binaryRuns` uses the step machine of the hosted model on the decoded module.
   A run that ends reads the report range at its end, as today. A run without an
   end reads it only at settled states: those from which the call depth never
   falls below its current value. A helper call that returns has no settled state,
   so its proof says nothing about the memory in the middle of the call. An
   infinite run always has infinitely many settled states. A report that is full
   at a settled state ends the reading as `exhausted`. A report that loses records
   between settled states is read as `goesWrong`.
2. The emitted code writes `0xFFFFFFFF` to the heap frontier before it traps for
   lack of memory. The model reads a trap with this frontier as `exhausted`, and
   any other trap as `goesWrong`. This includes the size checks of the helpers
   that run before the allocator. The value 1 would not do: `rewindFunction`
   refuses a frontier below its argument, so a host could no longer recover.

Reading every trap as `exhausted` would be wrong: it would hide real errors.

## Workaround

None. Proofs about programs that allocate cannot reach `Correct` before the second
part. Proofs about programs that report can use `binaryRuns`.

## Upstream tracking

None.

## Resolution and regression

Fixed. Repair A (`99e650dcb`, `BinaryModel` step-machine + `0xFFFFFFFF` OOM classifier) and Repair B (`d9961473c`, W7 emitter `0xFFFFFFFF` frontier mark before OOM traps across allocator, array, byte array, and string helpers) are both landed. `bugs/repro/BinaryModelExhaustion.lean` now verifies that the full-heap compiled pair run is read as `exhausted`, alongside end-to-end fill→trap→rewind→allocate regressions in `integration/talos/artifact/resident-{allocator,array,byte-array,string}-client.mjs`.
