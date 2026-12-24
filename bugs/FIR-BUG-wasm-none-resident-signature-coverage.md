---
id: FIR-BUG-wasm-none-resident-signature-coverage
status: confirmed
classification: compiler
lean-toolchain: leanprover/lean4:v4.37.0-rc2
lean-revision: 97c12b4b3a30da846df0acb6ea9bedffa21428ea
phase: wasm
pass: none
discovered-by: invariant-check
first-seen: 2026-12-24
reproduction: bugs/repro/ResidentSignature.lean
regression: none
---

# Summary

The closed binary backend checks external names in its support predicate.
The resident implementations also require compatible types. Consequently
the compiler can fail on a program admitted by the general coverage goal.

## Minimal reproduction

Build a module with one unary code entry and one unary external. Each
accepts an owned `tobject` and returns a `tobject`. The entry calls the
external with its argument and returns the result. Both declarations are
regular. Request the entry once. Use `Nat.add` as the external name.

## Exact commands

```sh
lake build Fir.Compiler.ContractProbes
lake env lean bugs/repro/ResidentSignature.lean
```

## Expected semantics

`Covers (binaryBackend lookup)` entails successful compilation whenever
the source checker accepts the entry, binary support holds and the entry
appears in the requested export list.

## Actual behavior

At `0976324bb` and the combined Wasm32 candidate `9f399cd35`, the program
passes all three premises. Lowering and checked tail-call elimination both
succeed. The resident call-site rewrite returns `incompatibleSignature 0`.
Changing only the external name to `String.decEq` reaches a different
resident family and returns `incompatibleExternal`. Using the unary
operation `Int.neg` succeeds.

## Proof or differential evidence

In the reproducer, `admitted_implies_supported` connects the executable
checks to `Accepted` and the exact support predicate for every decoder.
`coverage_requires_bytes` then derives successful byte generation from
the general coverage goal. Both proofs use only standard Lean axioms.
The particular admission and linker results come from executing the
compiler. The external is reached by a direct call, so removing unused
imports cannot resolve this case.

## Semantic impact

This refutes unconditional binary coverage on the current domain. It
affects `CompilerV2Goal` through its `Covers` conjunct regardless of
the decoder. It does not disprove the conditional theorem `Correct` or
establish a failure in the hosted backend.

## Classification and triage

The resident linker correctly checks signatures. An upstream producer
may always supply the usual type for `Nat.add`, but the quantified
support predicate allows a different type. A complete contract must
account for the relationship between each private primitive and its
resident implementation.

## Workaround

None. Keep the linker check and the approved goal intact during review.

## Upstream tracking

None.

## Resolution and regression

Open. Decide whether typed resident eligibility belongs in the binary
support contract or whether the compiler must emit defined refusals for
incompatible declarations, with matching source and target behavior.
