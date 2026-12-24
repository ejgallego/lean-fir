---
id: FIR-BUG-wasm-none-resident-signature-coverage
status: fixed
classification: compiler
lean-toolchain: leanprover/lean4:v4.37.0-rc2
lean-revision: 97c12b4b3a30da846df0acb6ea9bedffa21428ea
phase: wasm
pass: none
discovered-by: invariant-check
first-seen: 2026-12-24
reproduction: bugs/repro/ResidentSignature.lean
regression: Fir/Compiler/ContractProbes.lean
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

At `93e49fb5f` the reproducer proved `admitted_implies_supported`, which
connects the executable checks to `Accepted` and the support predicate of
that commit for every decoder. `coverage_requires_bytes` then derived
successful byte generation from the general coverage goal. Both proofs used
only standard Lean axioms. The external is reached by a direct call, so
removing unused imports cannot resolve this case.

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

Fixed in the Q1–Q4 Contract Freeze. The binary support predicate requires
`residentExtern`: the linker implements the external at its lowered signature.
`ResidentLinker.residentSignature?` takes that signature from the functions
that the helper families use for their own checks, cross-checked against Lean's
lowered signatures in `Fir/Compiler/InventoryProbes.lean`.

`Fir/Compiler/ContractProbes.lean` proves that both unary programs are outside
the binary domain and that the hosted backend supports a unary call whose
program passes the lowering check. It also compiles both operations at their
proper signatures. `bugs/repro/ResidentSignature.lean` verifies the updated
probes.
