---
id: FIR-BUG-wasm-none-binary-artifact-names
status: confirmed
classification: compiler
lean-toolchain: leanprover/lean4:v4.37.0-rc2
lean-revision: 97c12b4b3a30da846df0acb6ea9bedffa21428ea
phase: wasm
pass: none
discovered-by: invariant-check
first-seen: 2026-12-24
reproduction: bugs/repro/BinaryArtifactNames.lean
regression: none
---

# Summary

The artifact of the binary backend is the byte array. `TargetModel` asks for
the cache slots and the closure tables of an artifact by source name. The
bytes do not contain the names of private declarations.

## Minimal reproduction

A module has a private cached constant and an entry that reads it. Compile it
twice, with the constant named `a` and then `b`.

## Exact commands

```sh
lake build Fir.Compiler.ContractProbes
lake env lean bugs/repro/BinaryArtifactNames.lean
```

## Expected semantics

`slots` returns the names of the constants with a cache slot in the artifact.

## Actual behavior

Both programs are accepted and supported. Their slots are `a` and `b`. Their
bytes are equal, so no function of the bytes returns both answers.

## Proof or differential evidence

The guards in the reproduction check all three facts. This does not prove that
no `TargetModel` over bytes exists: a model could report no slots. It shows
that such a model cannot describe the slots that the compiler installed.

## Semantic impact

The hosted model reads both tables from the symbolic module in its artifact.
The binary model cannot reuse that definition. No miscompilation is known.

## Classification and triage

This is a question about the contract. The compiler and the bytes are correct.

## Workaround

None.

## Upstream tracking

None.

## Resolution and regression

Open. The artifact can carry the linked symbolic module and a proof that the
bytes are its encoding, as the hosted artifact does. Decoding and execution
would still use the bytes only.
