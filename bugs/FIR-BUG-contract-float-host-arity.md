---
id: FIR-BUG-contract-float-host-arity
status: closed-not-a-bug
classification: fir-semantics
lean-toolchain: leanprover/lean4:v4.37.1
lean-revision: 6be762c4573d467cf3159beda61a8e74cc269a36
phase: wasm
pass: none
discovered-by: proof
first-seen: 2026-12-28
reproduction: bugs/repro/FloatHostArity.lean
regression: bugs/repro/FloatHostArity.lean
---

# Summary

The proposed implication from `PureFollows` to `FloatFollows` for the
unguarded leaf host is false. The former uses a zipped parameter list.
The latter consumes every argument of a successful external request.

## Minimal reproduction

Declare unary `Float.neg` and supply two floating lanes directly to the
concrete external implementation. The first is positive zero.

## Exact commands

```sh
make talos-setup
lake -d .deps/talos-434/project build FirTalos.Binary.FloatBridge Fir.Compiler.ContractProbes
lake -d .deps/talos-434/project env lean --root=bugs/repro bugs/repro/FloatHostArity.lean
```

## Expected semantics

`FloatFollows` requires a successful reply to match the lane specification
for the whole request. Negation has no two-argument case.

## Actual behavior

`contentsAt` pairs arguments with parameters using `zip`. The unguarded
host answers negative zero. The lane specification returns `none`.

## Proof or differential evidence

The two guards check the response bits and the absence of a specification
result for exactly the same request. The host satisfies `PureFollows` by
`table_pureFollows` with reflexive host equality.

## Semantic impact

This rules out a proof shortcut. A well-formed bound request cannot supply
the extra argument. No supported program failure has been demonstrated.

## Classification and triage

The unguarded host has no obligation to reject this malformed input.
The proof must account for the difference between the two domains.

## Workaround

None needed in the compiler.

## Upstream tracking

Local proof boundary.

## Resolution and regression

Use the joint table's `typedTarget` and its `TypedCall` witness. Binding
checks the entire argument vector before the host is used. Keep the two
guards as a negative control for the unguarded implication.
