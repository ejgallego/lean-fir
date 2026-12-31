---
id: FIR-BUG-contract-oracle-rel-dead-alias-string-deceq
status: fixed
classification: fir-semantics
lean-toolchain: leanprover/lean4:v4.37.0-rc2
lean-revision: 97c12b4b3a30da846df0acb6ea9bedffa21428ea
phase: wasm
pass: none
discovered-by: invariant-check
first-seen: 2026-12-24
reproduction: Fir/Compiler/PrimitiveString.lean
regression: Fir/Compiler/PrimitiveString.lean
---

# Summary

The base mixed heap relation permits a dead location to share a live
string's address. A deterministic target oracle cannot implement both
outcomes required by `OracleRel` when both requests are well formed.

## Minimal reproduction

Allocate `"x"` with `allocateString`. Extend the source heap by a dead cell
and map its location to the address of the string. Pass the live location
twice to a borrowed `String.decEq` request. Repeat with the dead location.

## Exact commands

```sh
lake build Fir.Compiler.PrimitiveString
lake env leanchecker -v Fir.Compiler.PrimitiveString
```

## Expected semantics

For each well-formed request with related arguments the target oracle
must agree with the source meaning, including refusals.

## Actual behavior

The live comparison returns one. The second request is refused. The
target sees the same name, arguments, memory and world for both.

## Proof or differential evidence

`liveStringHeap_exists` constructs the initial pair of heaps.
`HeapRel.pushDeadAlias` preserves the base relation. The theorem
`noStringOracleRel_deadAlias` derived the contradiction from the old law, at
revision `96ccaa33f`. It is no longer true with the repair below.
`stringDecEqOracleRel` proves the repaired law for the same function.

## Semantic impact

`Request.wellFormed` checks the declaration and parameter bindings.
It leaves heap liveness to the caller. The conflict concerns the universal
oracle premise. Reachability from an accepted entry is a separate question.

## Classification and triage

`HeapRel.domainBound` keeps every mapped location in bounds.
`HeapRel.live` requires a mapping for every live cell. A dead cell may
retain a mapping. This affects the choice of representation for a hosted
target model.

## Workaround

The hosted model first used `LiveMappedHeapRel`, where every mapped location is
live. That was too strong, see `FIR-BUG-contract-open-field-at-external-call`.

## Upstream tracking

Local proof obligation. No upstream issue filed.

## Resolution and regression

Fixed in `261bd426e`. `OracleRel` and `Frugal` cover only the requests whose
reachable objects are live (`LiveArgs`). A request with a released argument is
outside the law. `stringDecEqOracleRel` proves the repaired law.
