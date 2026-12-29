---
id: FIR-BUG-wasm-none-int-ofnat-owned-nat-leak-and-table
status: fixed
classification: compiler
lean-toolchain: leanprover/lean4:v4.37.1
lean-revision: 6be762c4573d467cf3159beda61a8e74cc269a36
phase: wasm
pass: none
discovered-by: invariant-check
first-seen: 2026-12-27
reproduction: bugs/repro/IntOfNatOwnedNatLeakAndTable.lean
regression: bugs/repro/IntOfNatOwnedNatLeakAndTable.lean
---

# Summary

Lean 4's `Int.ofNat` and `Int.negSucc` take an **owned** `Nat` parameter
(`borrow = false`), yet (1) `ResidentBigNumeric.intOfNatFunction` and
`ResidentNumeric.intOfNatFunction` never decrement `valueParam`, leaking heap
`Nat`s (`≥ 2^31`), and (2) `PrimitiveTable.intTable` routes `Int.ofNat` and
`Int.negSucc` through `leafPrimitives` (`allLent`), refusing heap `Nat`
arguments whenever `borrow = false`.

## Minimal reproduction

1. Inspect `Fir.Wasm.Emit.ResidentBigNumeric.intOfNatFunction.body` and
   `ResidentNumeric.intOfNatFunction.body` (zero decrement calls on `valueParam`).
2. Evaluate `Fir.Compiler.Primitives.scalarPrimitives.meaning` on a request for
   `Int.ofNat` with `params := #[{ fvarId := ⟨`a⟩, binderName := `a, type := tobject, borrow := false }]`
   and a live heap `Nat` (`2^31`) in `h`.

## Exact commands

```sh
lake build Fir
lake env lean bugs/repro/IntOfNatOwnedNatLeakAndTable.lean
```

## Expected semantics

1. Emitted `Int.ofNat` (and `Int.negSucc`) must release their owned heap `Nat`
   argument (or reuse/return it without leaking a refcount share).
2. `scalarPrimitives` (`PrimitiveTable.intTable`) must accept Lean 4's actual
   owned signature (`borrow = false`) on heap `Nat ≥ 2^31`, releasing the
   consumed share rather than refusing with `"unsupported ownership"`.

## Actual behavior

1. `Fir/Wasm/Emit/ResidentBigNumeric.lean:1214-1244` (`intOfNatFunction`) and
   `Fir/Wasm/Emit/ResidentNumeric.lean:789-809` (`intOfNatFunction`) never
   decrement `valueParam` (confirmed owned in Lean 4.37.1 LCNF:
   `def Int.ofNat a : tobj := extern`).
2. `Fir/Compiler/PrimitiveTable.lean:214-215` places `Int.ofNat` and
   `Int.negSucc` in `intTable` -> `leafPrimitives` (`LeafPrimitives.lean:103-114`),
   where `allLent` returns `false` whenever `p.borrow = false` and `v` is a
   heap location, returning `.refuse "unsupported ownership"`.

## Proof or differential evidence

`bugs/repro/IntOfNatOwnedNatLeakAndTable.lean` showed both that
`ResidentBigNumeric.intOfNatFunction.body` and `ResidentNumeric.intOfNatFunction.body`
contained zero decrement calls, and that `scalarPrimitives.meaning` refuses
`Int.ofNat (2^31)` with an owned parameter. It now checks the repair.

## Semantic impact

Leaks owned heap `Nat`s in real programs (including `Std.Format.prettyM`) and
blocks `Tier1Goal` / `CompilerV2Goal` (`LinkerIntArith`) from covering
Lean-emitted `Int.ofNat` / `Int.negSucc` calls on heap `Nat ≥ 2^31`.

## Classification and triage

W7 emitter bug in `Fir/Wasm/Emit/ResidentBigNumeric.lean` /
`ResidentNumeric.lean` plus `Fir/Compiler/PrimitiveTable.lean` /
`LeafPrimitives.lean` ownership-table mismatch. Worker 9 alerted by
`fir/coord_agy`.

## Workaround

none

## Upstream tracking

none

## Resolution and regression

Fixed. The emitted helpers of `Int.ofNat`, `Int.negSucc` and `String.getUTF8Byte` release their owned number
after the result is made. `callPrimitives` in `Fir/Compiler/OwnedArguments.lean` gives these calls a meaning and
releases the number. The joint table proves this for `Int.negSucc` and `String.getUTF8Byte`. It has no entry for
`Int.ofNat` yet, so the contract does not cover programs that call it.
