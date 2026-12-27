---
id: FIR-BUG-wasm-none-noncanonical-natural-operand
status: fixed
classification: wasm-adapter
lean-toolchain: leanprover/lean4:v4.37.1
lean-revision: 6be762c4573d467cf3159beda61a8e74cc269a36
phase: wasm
pass: external-Nat.decEq
discovered-by: proof-and-executable-control
first-seen: 2026-12-26
reproduction: bugs/repro/NaturalOperandShape.lean
regression: bugs/repro/NaturalOperandShape.lean
tags: [program-instance, retain-control]
---

# Summary

`binaryHeapRel` accepted a live natural whose W6 decoder succeeds but whose
two-limb layout fails the W7 big-numeric validator. It now excludes this layout. The compiled `Nat.decEq`
control traps on that supplied layout, while its source call and ordinary
canonical allocation return the expected result.

## Minimal reproduction

Use the singleton heap containing `2^31`. At
`linkedReportFinish`, install a natural header with count 2 and a 48-byte
extent, then write limbs `[2^31, 0]`. The second limb is a redundant high zero.
The low limb represents the same natural under `readNatural`.

## Exact commands

From the worktree root, prepare the local Talos environment and run the
reproduction:

```sh
mkdir -p .deps/tmp
export LAKE_CACHE_DIR="$(bash scripts/fir-lake-cache-path.sh)" \
  LAKE_ARTIFACT_CACHE=true LAKE_RESTORE_ARTIFACTS=true \
  TMPDIR="$PWD/.deps/tmp" LEAN_NUM_THREADS=1
make talos-setup
lake -d .deps/talos-434/project build Fir.Validation.LCNF FirTalos.Binary.ExternalOperations
lake -d .deps/talos-434/project env lean \
  --root=bugs/repro bugs/repro/NaturalOperandShape.lean
```

No additional `LEAN_PATH` is needed. The command prints the witness theorem's
axioms, then compiles and executes the captured `Nat.decEq` control. It fails
with a Lean error if the source result, ordinary allocation control, immediate
control, or noncanonical trap differs from the recorded result.

This is an artifact-specific witness for the
[`spec-heap-big-numeric-canonical` discrepancy](FIR-BUG-wasm-none-spec-heap-big-numeric-canonical.md).
It proves the concrete object satisfies `LiveMappedHeapRel` and not
`binaryHeapRel` for any linked artifact within the report-floor budget, and the executable checks the
captured linked `Nat.decEq` body. It does not prove that the constructed start
satisfies `LegalInput` or that a source-produced start has this layout.

## Expected semantics

For the source control, `Nat.decEq (2^31) 0` returns false. An ordinary W6
`allocateNatural` representation and immediate-only values also run through
the linked binary and return false and true respectively. A memory layout
admitted at the binary helper boundary should preserve that result, or the
boundary must carry the stricter canonical natural shape required by the
resident helper.

## Actual behavior

W6 `readNatural` accepts the count-2 representation and returns `2^31`.
Before the fix `binaryHeapRel` admitted a matching singleton heap and memory under
the report floor budget. The captured linked big-numeric `Nat.decEq` traps with
`unreachable` on the same two-limb shape. Its post-trap memory still decodes
the natural successfully. The canonical `allocateNatural` control returns
false, and the immediate-only control returns true.

## Proof or differential evidence

`NaturalOperandShape.lean` proves that for every binary artifact with
`linkedReportFinish art.linked + floorBytes < wordModulus`, there are a
singleton `2^31` heap, address map and memory satisfying `LiveMappedHeapRel` and
`CanonicalFrom 0`, but not `binaryHeapRel art`; the mapped object starts at `linkedReportFinish`. The proof also establishes
`readNatural = .ok (2^31)`, header count 2, reserved words zero, a 48-byte
allocation, a zero high limb, and failure of `NaturalValidatorAdmission`.
`#print axioms` reports `[propext, Classical.choice, Quot.sound]` with no
`sorryAx`.

The executable portion checks Tier 1 acceptance and that `Nat.decEq` is
private, imported by the source binary, replaced by the linked big-numeric
body, and absent from linked imports. It checks source evaluation, the
noncanonical trap and post-trap read, ordinary canonical allocation, and an
immediate-only call.

## Semantic impact

This reproduces the Nat side of the representation and helper-ABI mismatch
already proved for natural and integer objects in
[`NatDecisionContract.lean`](../integration/talos/FirTalos/Binary/NatDecisionContract.lean).
W6's natural reader accepts redundant high zero limbs, while the W7
big-numeric validator requires the top limb to be nonzero. Validator
admission therefore did not follow from the old `binaryHeapRel` alone.

The checked theorem is about the heap relations, and the executable uses a
manually supplied `TargetInit`. This reproduction does **not** establish that
the constructed state satisfies the full public `LegalInput` predicate or
that an ordinary source-produced input can have this layout.

## Classification and triage

Classified as a W6/W7 adapter layout mismatch. The source and binary agree
for an ordinary canonical `allocateNatural` value; the mismatch appears only
when the resident helper receives a semantically readable but noncanonical
limb layout. The isolated `eqZero` control is a `program-instance` retained
for regression, not a replacement for a theorem over all binary starts.

## Workaround

Require and prove `NaturalValidatorAdmission` for the exact helper operands
at the binary boundary, or otherwise establish canonical shape at the
producer. No shared contract change is made by this reproduction.

## Upstream tracking

None.

## Resolution and regression

Fixed with the broader discrepancy
[`FIR-BUG-wasm-none-spec-heap-big-numeric-canonical`](FIR-BUG-wasm-none-spec-heap-big-numeric-canonical.md).
`binaryHeapRel` now includes `Numbers`, which fixes the limb count.
`binary_noncanonical_natural_witness` in the reproduction proves that the two-limb
layout is not related. Keep this reproduction as a `retain-control`
program-instance control. The executable still traps on the layout, as it should.

The older end-to-end Nat decision theorem in `NatDecisionContract.lean` still has
its `CanonicalArgsAt` premise for heap operands.
