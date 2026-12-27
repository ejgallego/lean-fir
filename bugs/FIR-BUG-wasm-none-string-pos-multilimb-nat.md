---
id: FIR-BUG-wasm-none-string-pos-multilimb-nat
status: fixed
classification: compiler
lean-toolchain: leanprover/lean4:v4.37.1
lean-revision: 6be762c4573d467cf3159beda61a8e74cc269a36
phase: wasm
pass: none
discovered-by: proof
first-seen: 2026-12-26
reproduction: Fir/Wasm/Emit/ResidentString.lean
regression: Fir/Wasm/Emit/ResidentString.lean
---

# Summary

`ResidentString` position helpers (`String.Pos.Raw.isValid`, `String.Pos.Raw.get`, `String.Pos.Raw.next` / `String.Internal.next`, `String.Pos.Raw.prev`, `String.Internal.offsetOfPos`, and `String.Pos.Raw.extract` / `String.Internal.extract`) validate their `Nat` position argument with the one-limb `ResidentNumeric.validateNaturalName`, causing them to trap (`unreachable`, classified as `.goesWrong`) on valid multi-limb `Nat` positions (`≥ 2^64`) where `Fir.Compiler.Primitives.stringTable` returns a defined value.

## Minimal reproduction

Any accepted Tier-1 call to `String.Pos.Raw.isValid "λ" ⟨2^64⟩`, `String.Pos.Raw.get "λ" ⟨2^64⟩`, `String.Pos.Raw.next "λ" ⟨2^64⟩`, or `String.Pos.Raw.prev "λ" ⟨2^64⟩`.

## Exact commands

Inspect the emitted helpers and `stringTable` definitions:

```sh
rg -n "def rawIsValidFunction|def rawGetFunction|def nextFunction|def rawPrevFunction|def validateNatural" \
  Fir/Wasm/Emit/ResidentString.lean Fir/Wasm/Emit/ResidentNumeric.lean
```

## Expected semantics

Per `Fir/Compiler/PrimitiveTable.lean` (`stringTable`) and Lean 4.37.1's `String.Pos.Raw` definitions:

- `String.Pos.Raw.isValid s ⟨2^64⟩ = false` (non-allocating `.scalar (.uint8 0)`).
- `String.Pos.Raw.get s ⟨2^64⟩ = 'A'` (non-allocating `.scalar (.uint32 65)`).
- `String.Pos.Raw.next s ⟨2^64⟩ = ⟨2^64 + 1⟩` (already computed by `ResidentBigNumeric` `Nat.add` if reached).
- `String.Pos.Raw.prev s ⟨2^64⟩ = ⟨2^64 - 1⟩` (already computed by `ResidentBigNumeric` `Nat.sub` if reached).

## Actual behavior

All of `rawIsValidFunction`, `rawGetFunction`, `nextFunction` (invoked by `rawNextFunction`), `rawPrevFunction`, `offsetOfPosFunction`, and `extractFunction` call `validateNatural positionParam` (`Fir/Wasm/Emit/ResidentString.lean:979-981`), which delegates to `ResidentNumeric.validateNaturalName` (`Fir/Wasm/Emit/ResidentNumeric.lean:159-162, 198-211`). That helper enforces `load32 object headerAux1Offset == 1` via `trapUnlessTrue` (`.unreachable`), unconditionally trapping on every canonical multi-limb `Nat` (`aux1 ≥ 2`) before reaching either the out-of-bounds fast return (`false` / `'A'` / `s.length` / `""`) or the big-numeric `Nat.add` / `Nat.sub` fallback.

## Proof or differential evidence

Discovered while auditing `ResidentString.lean` against `Fir/Compiler/PrimitiveTable.lean` (`stringTable`) for `FirTalos.Binary.LinkerStringRead`:

- `rawIsValidFunction` (`Fir/Wasm/Emit/ResidentString.lean:1505-1536`) cannot refine `stringTable ``String.Pos.Raw.isValid` on `LiveCall` / `canonicalLiveTarget` because `Leaf String.Pos.Raw` reads arbitrary `Nat` values (including multi-limb `.leaf (.natural (2^64))`), `leafHost` returns `.ok (.word32 (Word32.ofUInt8 0))`, and the emitted Wasm helper traps with `"unreachable"`.
- `rawGetFunction` (`Fir/Wasm/Emit/ResidentString.lean:1538-1567`) fails identically: `leafHost` returns `.ok (.word32 (Word32.ofUInt32 65))` while the emitted Wasm helper traps with `"unreachable"`.
- `nextFunction` (`Fir/Wasm/Emit/ResidentString.lean:1430-1467`) and `rawPrevFunction` (`Fir/Wasm/Emit/ResidentString.lean:1569-1616`) explicitly dispatch `highLocal ≠ 0` to `ResidentBigNumeric.externalName ``Nat.add` and `Nat.sub`, but never reach that branch for `≥ 2^64` because `validateNatural` traps first.

## Semantic impact

Directly falsifies `ScalarHelperOperation` / `MeetsContract binaryModel` for any program invoking `String.Pos.Raw.isValid`, `String.Pos.Raw.get`, `String.Pos.Raw.next`, `String.Pos.Raw.prev`, `String.Pos.Raw.extract`, or `String.Internal.offsetOfPos` on a multi-limb `Nat` position (`≥ 2^64`). Unlike `FIR-BUG-wasm-none-string-pushn-multilimb-oom`, `isValid`, `get`, `offsetOfPos`, and `extract` do not even exhaust memory on `≥ 2^64` — they have small, non-OOM answers.

## Classification and triage

W7 emitter bug in `Fir/Wasm/Emit/ResidentString.lean` (`validateNatural` / `rawIsValidFunction`, `rawGetFunction`, `nextFunction`, `rawPrevFunction`, `offsetOfPosFunction`, `extractFunction`). Fix by validating `positionParam` via `ResidentBigNumeric.validateNaturalName` and branching on `ResidentBigNumeric.naturalCountName > 1` (just as `pushnFunction` was fixed in `FIR-BUG-wasm-none-string-pushn-multilimb-oom`), returning `false` / `'A'` / `s.length` / `""` or delegating directly to `ResidentBigNumeric` `Nat.add` / `Nat.sub` for multi-limb positions.

## Workaround

none

## Upstream tracking

none

## Resolution and regression

Fixed in `Fir/Wasm/Emit/ResidentString.lean`: `offsetOfPosFunction`, `extractFunction`, `nextFunction`, `rawIsValidFunction`, `rawGetFunction`, and `rawPrevFunction` now validate `Nat` position argument(s) via `ResidentBigNumeric.validateNaturalName` and decode via `loadPositionParts` (branching on `ResidentBigNumeric.naturalCountName > 1` to set `highTarget = 1` for multi-limb positions `≥ 2^64`). Structural `#guard` checks in `Fir/Wasm/Emit/ResidentString.lean` verify that all six helpers call `ResidentBigNumeric.validateNaturalName` and `ResidentBigNumeric.naturalCountName` and never call the one-limb `ResidentNumeric.validateNaturalName`; V8/Node execution on `resident-string` confirms `isValid`, `get`, `next`, `prev`, `offsetOfPos`, and `extract` on `2^64`.
