---
id: FIR-BUG-wasm-none-concrete-promoted-nullary-enum
status: fixed
classification: compiler-runtime
lean-toolchain: leanprover/lean4:v4.37.0-rc2
phase: wasm
pass: none
discovered-by: adversarial-review
first-seen: 2026-12-24
reproduction: Fir/Wasm/Concrete/Runtime.lean
regression: Fir/Wasm/Concrete/SpecBridgeTests.lean
---

# Summary

The legacy concrete runtime accepts an empty constructor with tag `2^31`, even
though the bits32 source contract rejects that constructor shape. The concrete
path materializes it as a promoted natural object instead of rejecting the
invalid enum tag.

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

`cidx` fits the checked `UInt32` header lane, so `allocateConstructor` reaches
`encodeTagged`; its fallback allocates a persistent `.natural` marked as a
promoted tag.

## Expected semantics

For a nullary constructor, `Spec.layoutFits .bits32 .leanC` requires
`cidx ≤ 2147483647`. Reject an oversized nullary enum tag before allocation.
The invalid counterexample is outside the supported bits32 input set; all
valid nullary tags remain immediate and allocate no heap bytes.

## Semantic impact

The raw concrete operation exposes a representation for an input that the
source contract does not admit. This bypasses the constructor-tag invariant
and keeps the promoted-tag branch alive after bits32 natural and scalar
producers have moved to immediate or ordinary heap representations.

## Regression

`SpecBridgeTests.lean` checks that `Spec.layoutFits .bits32 .leanC` rejects the
`2^31` nullary tag and that `allocateConstructor` returns the matching
`headerValueOverflow`. Its existing upper-bound check keeps `2^31 - 1`
immediate and confirms the heap cursor does not move.

## Resolution

`allocateConstructor` now checks the same `Spec.layoutFits` condition before
encoding an empty constructor. `encodeTagged` has no heap fallback, and
large naturals continue through the ordinary limb-object path. Immediate-only
allocation and capacity proofs replace the promoted-tag producer theorem.

The old standalone compiler proof depended on `WasmSupported`, whose
`constructorTagFitsI32` premise only requires `cidx < 2^32`; it does not carry
the source layout check. The proof consumer now requires only the missing
non-reference bound `info.isRef = false → info.cidx ≤ maxTaggedPayload` in
`ReuseSupported` and the two capacity lemmas. This leaves all reference
constructor tags and budgets unchanged. For the Accepted path,
`Spec.layoutFits .bits32 .leanC` reduces to that bound when `isRef = false`,
using `layoutFits_implies_nullaryTagFits`; no full layout premise is added to
the compiler proof domain and no `Accepted` parameter is added.

Lean Beam refreshed `Fir/Wasm/Concrete/SpecBridgeTests.lean` with zero errors;
the Talos compiler consumer and scalar-box negative-control consumer also
refreshed with zero errors.
