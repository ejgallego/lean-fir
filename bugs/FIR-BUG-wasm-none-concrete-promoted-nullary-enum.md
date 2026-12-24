---
id: FIR-BUG-wasm-none-concrete-promoted-nullary-enum
status: fixed
classification: fir-semantics
lean-toolchain: leanprover/lean4:v4.37.0-rc2
lean-revision: 97c12b4b3a30da846df0acb6ea9bedffa21428ea
phase: wasm
pass: none
discovered-by: adversarial-review
first-seen: 2026-12-24
reproduction: Fir/Wasm/Concrete/Runtime.lean
regression: Fir/Wasm/Concrete/SpecBridgeTests.lean
---

# Summary

At `5228f35a7`, the legacy concrete runtime accepts an empty constructor
with tag `2^31` even though the bits32 source contract rejects that shape.

## Minimal reproduction

```lean
def oversizedEmptyInfo : LCNF.CtorInfo := {
  name := `Test.OversizedEmpty, cidx := 2147483648,
  size := 0, usize := 0, ssize := 0 }

Spec.layoutFits .bits32 .leanC oversizedEmptyInfo = false

match allocateConstructor MemoryState.initial oversizedEmptyInfo #[] with
| .ok (state, word) =>
    word.classify == .heap && state.heapCursor == heapBase + 40 &&
      readTag state word == .ok 2147483648
| .error _ => false
```

## Exact commands

Use the worktree Lake environment to check the regression and the capacity
proofs for the production allocator.

```sh
lake build Fir.Wasm.Concrete.SpecBridgeTests Fir.Wasm.Concrete.ConstructorAllocationCorrectness
make talos-setup
lake -d "$PWD/.deps/talos-434/project" build FirTalos.ConcreteCompilerCorrectness FirTalos.ConcreteResidentScalarBox
```

## Expected semantics

For a nullary constructor, `Spec.layoutFits .bits32 .leanC` requires
`cidx ≤ 2147483647`. Reject an oversized nullary enum tag before allocation.
All valid nullary tags remain immediate and allocate no heap bytes.

## Actual behavior

`cidx` fits the checked `UInt32` header lane, so the old allocator reaches
`encodeTagged`. Its fallback allocates a persistent `.natural` marked as a
promoted tag and moves the heap cursor by 40 bytes.

## Proof or differential evidence

`SpecBridgeTests.lean` checks that `Spec.layoutFits .bits32 .leanC` rejects the
`2^31` nullary tag and that `allocateConstructor` returns the matching
`headerValueOverflow`. Its existing upper-bound check keeps `2^31 - 1`
immediate and confirms the heap cursor does not move.

## Semantic impact

The legacy fallback gives some malformed nullary values a heap identity
and an allocation cost even though legal enum tags are always immediate.

## Classification and triage

This discrepancy concerns the raw concrete allocator. Its witness is
outside the supported bits32 input set. It establishes no failure of
compilation for accepted programs.

## Workaround

None needed for programs satisfying the source layout contract.

## Upstream tracking

Local to FIR's concrete runtime.

## Resolution and regression

`allocateConstructor` now checks the same `Spec.layoutFits` condition before
encoding an empty constructor. `encodeTagged` has no heap fallback, and
large naturals continue through the ordinary limb-object path. Immediate-only
allocation and capacity proofs replace the promoted-tag producer theorem.

The old standalone compiler proof depended on `WasmSupported`, whose
`constructorTagFitsI32` premise only requires `cidx < 2^32`. It omits
the source layout check. The proof consumer now requires the missing
non-reference bound `info.isRef = false → info.cidx ≤ maxTaggedPayload` in
`ReuseSupported` and the two capacity lemmas. This leaves all reference
constructor tags and budgets unchanged. For the Accepted path,
`Spec.layoutFits .bits32 .leanC` reduces to that bound when `isRef = false`,
using `layoutFits_implies_nullaryTagFits`. The separate legacy reuse proof
has a narrower domain. The `Accepted` and binary support predicates are
unchanged.
