---
id: FIR-BUG-wasm-none-descriptor-lifetime-size
status: fixed
classification: validation-harness
lean-toolchain: leanprover/lean4:v4.37.0-rc2
lean-revision: 97c12b4b3a30da846df0acb6ea9bedffa21428ea
phase: wasm
pass: none
discovered-by: differential-test
first-seen: 2026-12-24
reproduction: integration/talos/artifact/repro-concrete-descriptor-lifetime.mjs
regression: integration/talos/artifact/repro-concrete-descriptor-lifetime.mjs
---

# Summary

The descriptor lifetime test expects the old eight-byte object slots and
stops before it can check the replacement descriptor on Wasm32.

## Minimal reproduction

Release a two-object constructor. Allocate a one-object constructor with
two scalar bytes through the resident helper. Both occupy the same size class.

## Exact commands

Run `FIR_PRETTYM_EXHAUSTIVE_CHECKPOINTS=1 bash integration/talos/artifact/check.sh`.
With the generated artifacts in place, run the focused check from
`integration/talos/artifact`.

```sh
node repro-concrete-descriptor-lifetime.mjs \
  _build/source-pretty-format-resident-releases.wasm \
  _build/source-pretty-format-resident-allocator.wasm.json
```

## Expected semantics

`ConstructorLayout.ofInfo` uses a 32-byte header, four-byte object slots and
eight-byte alignment. The old payload occupies eight bytes. The replacement
occupies six bytes plus two bytes of padding. Both blocks use 40 bytes.

## Actual behavior

At `96734f157` the allocator reused the exact address and the header
reported 40 bytes. The test failed because it required 48.

## Proof or differential evidence

The focused test reproduced the failure. The adjacent descriptor provenance
and managed lifecycle tests both passed on the same artifacts.

## Semantic impact

The stale expectation prevents the test from reaching the persistence and
descriptor-arity checks. No allocator error was observed.

## Classification and triage

The Lean layout and both allocators agree. The expected value in the
JavaScript test predates the Wasm32 slot change.

## Workaround

None.

## Upstream tracking

None.

## Resolution and regression

Fixed in `7e1cc9fc6`. The regression checks the size of both occupants as
well as exact address reuse. It then verifies the replacement's descriptor
arity and persistence after publication.
