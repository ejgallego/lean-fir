---
id: FIR-BUG-wasm-none-spec-heap-big-numeric-canonical
status: fixed
classification: fir-semantics
lean-toolchain: leanprover/lean4:v4.37.1
lean-revision: d4ee54c359ed72364340c3ee6ecfed553ae53877
phase: wasm
pass: none
discovered-by: proof
first-seen: 2026-12-26
reproduction: integration/talos/FirTalos/Binary/NatDecisionContract.lean
regression: integration/talos/FirTalos/Binary/NatDecisionContract.lean
---

# Summary

`SpecHeap.ObjectRel` and `CanonicalFrom 0` admit non-canonical heap `Natural` and `Integer` objects
with trailing zero limbs (and, for `Natural`, non-zero reserved `aux2`/`aux3`
or excess `allocationBytes`), whereas the emitted `ResidentBigNumeric`
validators trap with `"unreachable"` on those objects. Before the fix,
`BinaryModel.binaryHeapRel` and `MemRel true` admitted them too, since both asked
for no more than these two relations.

## Minimal reproduction

Construct a 1-page `MemoryState` (`nonCanonNatMem` / `nonCanonIntMem` in
`integration/talos/FirTalos/Binary/NatDecisionContract.lean`) containing a
single live heap object at `addrBase = 1024`:

1. **Natural (`2^31`)**: `Header` with `kind = .natural`, `live = true`,
   `persistent = false`, `refCount = 1`, `allocationBytes = 48`,
   `aux0 = bigNaturalMarker`, `aux1 = 2`, `aux2 = 0`, `aux3 = 0`, and 64-bit
   limbs `[2^31, 0]` (trailing zero limb).
2. **Integer (`2^30`)**: `Header` with `kind = .integer`, `live = true`,
   `persistent = false`, `refCount = 1`, `allocationBytes = 48`,
   `aux0 = integerSignMagnitudeMarker`, `aux1 = 2`, `aux2 = 0`, `aux3 = 0`,
   and 64-bit limbs `[2^30, 0]` (trailing zero limb).

Both states satisfy `Spec.ObjectWF`, `SpecHeap.HeapRel`, `LiveMappedHeapRel` and
`CanonicalFrom 0`, before the fix also `MemRel true`, and `readNatural` / `readInteger`
decode them cleanly to `2^31` / `2^30` (so `scalarExternalTarget` succeeds
with `true` (`1`) on `Nat.decEq` / `Int.decEq`). However,
`ResidentBigNumeric.validateNaturalFunction` and `validateIntegerFunction`
check `requireTopNonzero` on the top limb (`index = aux1 - 1 = 1`), observe
`low = 0 ∧ high = 0`, and trap with `"unreachable"`.

## Exact commands

```sh
export LAKE_CACHE_DIR="$(bash "$(git rev-parse --show-toplevel)/scripts/fir-lake-cache-path.sh")" LAKE_ARTIFACT_CACHE=true LAKE_RESTORE_ARTIFACTS=true
lake -d .deps/talos-434/project build FirTalos.Binary.NatDecisionContract
```

Inspect the kernel-checked theorems in
`integration/talos/FirTalos/Binary/NatDecisionContract.lean`:
- `nonCanonicalNatural_discrepancy`
- `nonCanonicalNatural_validate_traps`
- `nonCanonicalInteger_discrepancy`
- `nonCanonicalInteger_validate_traps`

## Expected semantics

Every concrete heap `Natural` and `Integer` admitted by the public compiler
heap relation (`SpecHeap.ObjectRel` / `BinaryModel.binaryHeapRel` /
`MemRel true`) should satisfy the canonical representation enforced by the
resident big-numeric validators (`NaturalValidatorAdmission` /
`IntegerValidatorAdmission`): exact `allocationBytes = headerBytes + 8 * aux1`,
`aux1 = (naturalLimbs magnitude).length` (no trailing zero limbs), and
`aux2 = 0 ∧ aux3 = 0` for `Natural` (`aux3 = 0` for `Integer`).

## Actual behavior

This was the state before the fix. The first three points still hold.

- `Fir/Wasm/Concrete/SpecHeap.lean` (`ObjectRel`) only checks
  `headerBytes + 8 * hdr.aux1.toNat ≤ hdr.allocationBytes.toNat` and
  `readNaturalLimbs ... hdr.aux1.toNat = .ok n` for `.natural`, and omits the
  canonical limb-count check `hdr.aux1.toNat = (naturalLimbs (integerMagnitude i)).length`
  for `.integer`.
- `Fir/Wasm/Concrete/SpecHeapCanonical.lean` (`CanonicalFrom`) only enforces
  `hdr.ExactWords` and `hdr.persistent = true → hdr.refCount = 0`.
- `Fir/Wasm/Emit/ResidentBigNumeric.lean` (`validateCommonFunction`,
  `validateNaturalFunction`, `validateIntegerFunction`) traps with
  `"unreachable"` whenever `allocationBytes ≠ 32 + 8 * aux1`, `aux2 ≠ 0` or
  `aux3 ≠ 0` (for `Natural`), or the top limb is zero (`requireTopNonzero`).

## Proof or differential evidence

All four counterexample theorems are kernel-checked in
`integration/talos/FirTalos/Binary/NatDecisionContract.lean` with only
standard Lean axioms:

- `nonCanonicalNatural_discrepancy` proves `nonCanonNatMem` satisfies
  `Spec.ObjectWF`, `LiveMappedHeapRel`, `CanonicalFrom 0`, and
  `readNatural nonCanonNatMem addrBase = .ok (2 ^ 31)`, while failing
  `CanonicalBigNumericHeap`. Before the fix it also proved `MemRel true`. Now it
  proves `¬ MemRel true`.
- `nonCanonicalNatural_validate_traps` proves
  `Wasm.run fuel n core.validateNaturalIdx store [.i32 (UInt32.ofNat addrBase.value)] env = .Trap store "unreachable"`
  for any store matching `nonCanonNatMem` (with `exists_residentMem_of_onePage`
  constructing an explicit 1-page `Wasm.Mem`).
- `nonCanonicalInteger_discrepancy` and `nonCanonicalInteger_validate_traps`
  prove the exact same discrepancy for `Integer` (`2^30` stored as `[2^30, 0]`).

This is the `SpecHeap` / `binaryHeapRel` counterpart of the earlier
`LiveHeapRel` discrepancy fixed in
`bugs/FIR-BUG-wasm-none-natural-validator-refinement-admission.md`.

## Semantic impact

Any unconditional `MeetsContract binaryModel` theorem for compiled binaries
calling `ResidentBigNumeric` helpers (`Nat.decEq/Lt/Le`, `Int.decEq/Lt/Le`,
`Nat.add/sub`, `Int.add/sub/neg/natAbs`, etc.) was falsified on initial heaps
satisfying the old `binaryHeapRel` unless either (a) `SpecHeap.ObjectRel` /
`CanonicalFrom` is strengthened to require canonical big-numeric
representations (`NaturalValidatorAdmission` / `IntegerValidatorAdmission`),
or (b) the contract restricts entry inputs to canonical big-numeric heaps
(or non-big-numeric / immediate-only inputs).

## Classification and triage

Classified as `fir-semantics` (W6 heap refinement contract defect in
`SpecHeap.ObjectRel` / `SpecHeapCanonical.CanonicalFrom`, mirroring
`FIR-BUG-wasm-none-natural-validator-refinement-admission`). The resident
validators deliberately enforce canonical representation so big-numeric
comparisons and arithmetic can rely on normalized limb counts.

## Workaround

In `FirTalos.Binary.NatDecisionContract`, we prove:
1. Unmodified `MeetsContract binaryModel` for modules whose inputs carry no
   non-canonical heap `Natural`/`Integer` (including all immediate `Nat`/`Int`
   inputs); and
2. Full `MeetsContract` for arbitrary-limb heap `BigNat`/`BigInt` inputs
   under the explicit `CanonicalBigNumericHeap` heap refinement predicate
   (`canonicalBinaryModel`). This premise is still there. It can go now that
   `Numbers` gives the admission of the validators.

## Upstream tracking

none

## Resolution and regression

Fixed by the invariant `Numbers` of `Fir/Wasm/Concrete/SpecHeapNumbers.lean`. It is
a field of `Free`, so `MemRel true` includes it, and a conjunct of `BinaryBlocks`,
so `binaryHeapRel` includes it. `SpecHeap.ObjectRel` and `CanonicalFrom` did not
change. For each live mapped number `Numbers` fixes the limb count. For a natural it
also fixes the extent and the zero words `aux2` and `aux3`, and says that the value
does not fit in a tagged word.

`natural_admission` and `integer_admission` in `Fir/Compiler/NumberAdmission.lean`
derive what both validators check. Allocation, reuse, updates, counts and releases
keep the invariant.

The regression is in `NatDecisionContract.lean`. `nonCanonicalNatural_discrepancy`
and `nonCanonicalInteger_discrepancy` now prove `¬ MemRel true` for the two memories
above. A foreign host or an initial memory with 2^31 stored as `[2^31, 0]` is
therefore outside the contract.
