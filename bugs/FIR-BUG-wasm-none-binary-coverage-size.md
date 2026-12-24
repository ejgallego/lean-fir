---
id: FIR-BUG-wasm-none-binary-coverage-size
status: fixed
classification: compiler
lean-toolchain: leanprover/lean4:v4.37.0-rc2
lean-revision: 97c12b4b3a30da846df0acb6ea9bedffa21428ea
phase: wasm
pass: none
discovered-by: invariant-check
first-seen: 2026-12-24
reproduction: none
regression: integration/talos/FirTalos/Binary/CompiledDecode.lean
---

# Summary

`Covers` asks for an artifact of every accepted and supported program. It has
no size limit. A Wasm section holds less than 4 GiB, so a large enough program
has no artifact.

## Minimal reproduction

Take an accepted function whose body makes `n` calls in a row to another
function of the module. For each `n` it is accepted and supported. Each call
is at least two bytes of code, and no pass removes it. For `n = 2 ^ 32` the
code section would be larger than 4 GiB. The program is too large to run.

## Exact commands

```sh
cd .deps/talos-434/project && lake build FirTalos.Binary.CompiledDecode
```

## Expected semantics

The coverage goal holds for each program in the domain, or the domain
excludes the programs that the format cannot represent.

## Actual behavior

The encoder writes each size as an unbounded LEB128 number and does not check
it. It returns bytes that are not valid Wasm. The decoder rejects them, so the
export lookup fails and `binaryBackend.compile` returns an error.

## Proof or differential evidence

`CompilerImports.decodeSection_noOk_of_large` proves that no section of 4 GiB
or more decodes. The step from the source program to the section size is an
argument, not a proof. In the other direction,
`CompiledDecode.artifact_of_compileBinary` proves that every compiled binary of
at most 256 MiB gives an artifact.

## Semantic impact

`CompilerV2Goal` is false through its `Covers` conjunct when the lookup decodes
the bytes. `Correct` is not affected. No program of a realistic size is
affected.

## Classification and triage

The limit comes from the target format. It is independent of the signature
question in `FIR-BUG-wasm-none-resident-signature-coverage`.

## Workaround

None.

## Upstream tracking

None.

## Resolution and regression

Fixed in the Q1–Q4 Contract Freeze. `Fir/Compiler/Contract.lean` defines
`maxBinaryBytes := 2 ^ 28` (256 MiB) and `binaryTooLargeError`, and
`compileBinaryArtifact` refuses binaries exceeding `maxBinaryBytes` with
`binaryTooLargeError` instead of emitting unrepresentable oversized bytes.
`TargetBackend` adds `tooLarge : CompileError → Prop := fun _ => False`
(leaving `hostedBackend` coverage unconditional via `hostedBackend_covers_iff`),
`binaryBackend` sets `tooLarge := fun e => e = binaryTooLargeError`, and
`Covers` permits either a `CompiledArtifact` or a `tooLarge` refusal.
`integration/talos/FirTalos/Binary/CompiledDecode.lean` aligns
`maxBytes := Fir.Compiler.Contract.maxBinaryBytes` and derives decoding and
artifact formation directly from `compileBinary_size_le`.
