---
id: FIR-BUG-wasm-none-linker-silent-report
status: fixed
classification: wasm-adapter
lean-toolchain: leanprover/lean4:v4.37.1
lean-revision: 6be762c4573d467cf3159beda61a8e74cc269a36
phase: wasm
pass: none
discovered-by: refinement-proof
first-seen: 2026-12-25
reproduction: integration/talos/FirTalos/HostedExternalVisibility.lean
regression: integration/talos/FirTalos/Binary/HostedAgrees.lean
---

# Summary

The binary linking proof at `1b5d5afda` compared resident reports with
the entire internal hosted log. A successful private import without a
report breaks that invariant even when both public traces are empty.

## Minimal reproduction

Use the private, unreported call in `HostedExternalVisibility.lean`. The
hosted log grows by one and the public observation is absent. With an
empty resident report area and room for it, the old invariant is impossible
regardless of the observer.

## Exact commands

Run `make talos-setup` and build `FirTalos.Binary.HostedAgrees` and
`FirTalos.HostedExternalVisibility` in the prepared Talos project. With
the same environment on `1b5d5afda`, the following proof checks.

```lean
import FirTalos.Binary.HostedAgrees
open Wasm FirTalos.Linking FirTalos.Concrete FirTalos.Binary.BinaryModel Fir.Compiler.Contract
theorem old_image_rejects_silent {n : Wasm.Module} {mem : Wasm.Mem}
    {e : Fir.Wasm.Concrete.ConcreteExternalEvent} {observe : Fir.Wasm.Concrete.ConcreteExternalEvent → Option Observed}
    (fits : (reportDescriptor n).finish ≤ mem.pages * 65536)
    (empty : readPanicReports mem (reportDescriptor n) = .ok (#[], false)) :
    ¬ ReportImage n observe mem.bytes #[e] := by
  rintro ⟨events, full, read, _, complete⟩
  have eq : readPanicReports mem (reportDescriptor n) = .ok (events, full) := read mem.pages fits
  rw [empty] at eq
  cases eq
  have impossible : 0 = 1 := complete rfl
  contradiction
```

## Expected semantics

Private calls without reports leave both public prefixes unchanged.
Reports must still appear in order, including at exhaustion.

## Actual behavior

The old completion equation required one report for one silent call.

## Proof or differential evidence

The proof above derives a contradiction directly from the empty report
read. The hosted call and its visibility are checked independently by
`checkImportProjection`.

## Semantic impact

This blocks the general operation proof for resident private imports.
It does not demonstrate an incorrect result of the emitter.

## Classification and triage

The binary observer proof owns the relation between low memory and the
hosted log. The executable hosted projection already drops hidden calls.

## Workaround

None.

## Upstream tracking

None.

## Resolution and regression

`ReportImage.silent` proves preservation under any unreported call,
including after overflow. `Ideal.Laws.project_runs` proves projection of
finite runs, silent paths, streams with infinitely many observations and
streams with only a finite visible prefix. `Linked.hosted_runs` uses this
projection and the closed resident world. Comparing that result to an
actual hosted behavior additionally requires world agreement.

At the artifact boundary, `binaryArtifactRefines_of_hosted` derives the
world condition from `ClosedOutcome` on the source side. Linking retains
the binary run's actual cut. The theorem assumes a hosted simulation and
the operation implementations for non-void calls without lazy slots.
