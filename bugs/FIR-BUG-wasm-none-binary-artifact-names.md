---
id: FIR-BUG-wasm-none-binary-artifact-names
status: fixed
classification: compiler
lean-toolchain: leanprover/lean4:v4.37.0-rc2
lean-revision: 97c12b4b3a30da846df0acb6ea9bedffa21428ea
phase: wasm
pass: none
discovered-by: invariant-check
first-seen: 2026-12-24
reproduction: bugs/repro/BinaryArtifactNames.lean
regression: bugs/repro/BinaryArtifactNames.lean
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

Fixed in the Q1–Q4 Contract Freeze. `Fir/Compiler/Contract.lean` defines
`BinaryArtifact` pairing `bytes : ByteArray` with `linked : Fir.Wasm.Module`
and `encodes : Fir.Wasm.Emit.encode linked = .ok bytes`, and sets
`binaryBackend.Artifact := BinaryArtifact`. `lookupExport` continues to decode
`art.bytes` only, and `BytesOnlyRuns` (included in `CompilerV2Goal` and probed
in `Fir/Compiler/ContractProbes.lean`) guarantees `Runs` depends only on
`art.bytes`. `bugs/repro/BinaryArtifactNames.lean` verifies that equal-byte
artifacts still expose distinct `linked.initializers` (`a` vs `b`) while
preserving byte-only execution invariance.

Since the warm start of the binary model
(`bugs/FIR-BUG-wasm-none-binary-model-warm-cache.md`), a start state names its
filled caches and a result names the caches that it leaves. `BytesOnlyRuns`
therefore compares artifacts with equal bytes and equal `slots`. The two
artifacts of the reproduction have equal bytes and different slots.
