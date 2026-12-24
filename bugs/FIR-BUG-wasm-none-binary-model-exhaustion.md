---
id: FIR-BUG-wasm-none-binary-model-exhaustion
status: confirmed
classification: fir-semantics
lean-toolchain: leanprover/lean4:v4.37.1
lean-revision: 78f3e2cfc3289d521a7a045739d9f4d0eea95dca
phase: wasm
pass: none
discovered-by: refinement-proof
first-seen: 2026-12-25
reproduction: bugs/repro/BinaryModelExhaustion.lean
regression: none
---

# Summary

`binaryModel` reads two kinds of legal runs as behaviors that no source run
allows, so `Contract.Correct binaryModel prims` is false as stated:

1. A run that uses up its memory is read as `goesWrong`.
2. A run that never ends is read with an empty trace, even if it reported a panic.

The programs proved so far do not allocate and do not report, so their proofs
are not affected.

## Minimal reproduction

`fun x y => (x, y)`, compiled to bytes and accepted by the ownership checker. The
next free address is 8 bytes below 4 GiB. The source returns a pair. The bytes
trap in the allocator, and `interpretResult` answers `goesWrong`.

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
  helpers does. `moduleValidCut` knows only the overflow of the panic report.
- `Wasm.run` returns no store when its fuel ends, so `moduleRuns` cannot see the
  report of a run without an end, and uses `#[]`. It also reads a run that
  reports forever as silent.

## Proof or differential evidence

The reproduction proves that such a trap is read as `goesWrong`, that this never
refines a source run that returns, and that the empty trace does not refine a
source run that reported something. It also runs the compiled pair. The full
heap in that run is built by hand: 65536 pages, and the frontier set with the
module's own `fir_heap_set_frontier`. The existence of a legal start with that
heap is argued from `binaryHeapRel`, and not proved.

## Semantic impact

None on compiled programs. The top-level theorem cannot be proved for the binary
model before the model changes.

## Classification and triage

A defect of the target model, and one piece of missing information in the emitted
code. Proposed repair:

1. `binaryRuns` uses the step machine of the hosted model on the decoded module.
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

None. Proofs about programs that allocate or report must not use `binaryRuns` yet.

## Upstream tracking

None.

## Resolution and regression

Open. The regression will be the full-heap run of the reproduction, read as
`exhausted`.
