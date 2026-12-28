---
id: FIR-BUG-contract-primitive-signature-gaps
status: confirmed
classification: fir-semantics
lean-toolchain: leanprover/lean4:v4.37.1
lean-revision: 6be762c4573d467cf3159beda61a8e74cc269a36
phase: wasm
pass: none
discovered-by: proof
first-seen: 2026-12-28
reproduction: Fir/Compiler/PrimitiveSignatureProbes.lean
regression: integration/talos/FirTalos/Binary/SignatureGaps.lean
---

# Summary

Five family predicates cannot apply to the declarations Lean produces.
The linker's ABI check succeeds for each of those declarations.

## Minimal reproduction

Fetch the impure signature of `Int.negSucc`. Its argument is owned.
The unary predicate `IntArith.OneObject` requires a borrowed argument.
Both have the same lowered parameter lane.

## Exact commands

```sh
lake build Fir.Compiler.PrimitiveSignatureProbes
make talos-setup
lake -d .deps/talos-434/project build FirTalos.Binary.SignatureGaps
```

## Expected semantics

A proof advertised for a captured declaration must hold for its actual
argument ownership and result type. A stronger ownership or result premise
restricts the declarations to which the proof can be applied.

## Actual behavior

| Declaration | Lean | Family predicate |
| --- | --- | --- |
| `String.utf8ByteSize` | tagged result | general object result |
| `String.length` | tagged result | general object result |
| `ByteArray.size` | tagged result | general object result |
| `String.getUTF8Byte` | owned position | borrowed position |
| `Int.negSucc` | owned input | borrowed input |

The byte array size entry is separate. The other four appear in families
of `All.entry`. A successful ABI comparison alone establishes none of these
coverage claims.

## Proof or differential evidence

[The probes](../Fir/Compiler/PrimitiveSignatureProbes.lean) check each
registered signature against Lean, lower the real declaration and test a
generated caller. They flip each borrow flag individually, preserving the
ABI while breaking the signature check. They also reject a general object
result for each tagged row. [The proofs](../integration/talos/FirTalos/Binary/SignatureGaps.lean)
show that any module with the registered declaration fails the corresponding
family predicate.

## Semantic impact

This is a coverage gap. It does not refute a theorem whose premises exclude
these declarations. See also the [owned Nat](FIR-BUG-wasm-none-int-ofnat-owned-nat-leak-and-table.md)
and [container size](FIR-BUG-wasm-none-string-bytearray-2gb-tagged-limit.md) issues.

## Classification and triage

The proof family and runtime must both meet the source signature. The
registry checks the required shape without asserting that coverage holds.

## Workaround

None. Preserve the existing predicates until the stronger conclusions are
proved for real calls.

## Upstream tracking

Local.

## Resolution and regression

Establish the size bound for tagged results and account for the last
owned reference on both host and helper paths. Migrate each family to
`Declared` and its proof-producing check, replacing the corresponding
negative result with a positive coverage theorem.
