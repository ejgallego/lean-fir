---
id: FIR-BUG-wasm-none-browser-adapter-slot-width
status: fixed
classification: compiler
lean-toolchain: leanprover/lean4:v4.37.0-rc2
lean-revision: 97c12b4b3a30da846df0acb6ea9bedffa21428ea
phase: wasm
pass: none
discovered-by: invariant-check
first-seen: 2026-12-24
reproduction: scripts/test_wasm_browser_layout.mjs
regression: scripts/test_wasm_browser_layout.mjs
---

# Summary

Five FIR browser adapters still write eight bytes for each four-byte
object slot. Object projections can read zero in place of the second
field. The packed scalar area also begins at the wrong address.

## Minimal reproduction

Use any of the Illuminate hit scene, spatial hit scene, player, selection
player or VBP Verso viewer writers to encode a constructor with fields
`[3, 5, 7]` and scalar bytes `[37, 39]`. Attach a `ConcreteHost` to the
same linear memory and project field 1.

## Exact commands

```sh
node --test scripts/test_wasm_browser_layout.mjs
```

## Expected semantics

The host reads 5 at offset 36. The two scalar bytes start at offset 44.
The 32-byte header and payload require 48 bytes after alignment.

## Actual behavior

At `c2d2dbe24` all five writers put 5 at offset 40. Their padding makes the
host read 0 at offset 36. The corresponding readers expect zero padding in
the space occupied by the adjacent field in the Wasm32 layout.

## Proof or differential evidence

The test reads actual adapter output through the independent production
host. `Fir.Wasm.Concrete.objectSlotBytes_eq` gives the object width.
Big integer limbs still occupy eight bytes. The test exercises the
layout without building the older pinned client applications.

## Semantic impact

The mismatch changes object and array contents crossing the JavaScript
boundary. A player state update can overwrite its adjacent field.

## Classification and triage

The encoders own the input layout. The Wasm32 projection and the concrete
host agree on the four-byte stride.

## Workaround

None.

## Upstream tracking

None.

## Resolution and regression

The five adapters read and write a single four-byte word at each field
or array position. The player sizes a persistent state with its normal
constructor layout calculation. Numeric limbs keep their eight-byte
stride. All five differential cases now pass. The harness also exercises
adjacent-field writes, packed scalars, array reads, persistent player
copies and multi-limb arithmetic inputs.
