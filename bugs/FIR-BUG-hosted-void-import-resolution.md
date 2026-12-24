---
id: FIR-BUG-hosted-void-import-resolution
status: confirmed
classification: concrete-resolver
lean-toolchain: leanprover/lean4:v4.37.0-rc2
lean-revision: d5cb44133a2bbe5e75869fb5a51f4326540a41e6
phase: wasm
pass: none
discovered-by: invariant-check
first-seen: 2026-12-24
reproduction: Fir/Wasm/Lower.lean#lowerWithClosureTargetFilter
regression: none
---

# Summary

The symbolic module validator accepts a valid zero-result external import,
while the concrete host resolver rejects it because it requires a singleton
result signature.

## Minimal reproduction

Add an `.extern` declaration with `type := LCNF.ImpureType.void` to the
supported `Fir.Wasm.supportedScalarProjectionProgram`, then lower it with the
production `Fir.Wasm.lower`. The emitted module has a supported
`.scalarProj` runtime import with a concrete host, followed by the external
import whose signature has zero results. `Fir.Wasm.validateModule` accepts
the emitted module.

## Exact evidence

The executable `#guard` probe in
`.deps/read-resolution/Counterexample.lean` establishes all of the following:

- the combined LCNF program is `supportedProgram`;
- `Fir.Wasm.lower` emits one `.scalarProj` runtime operation and the appended
  `voidExternal` import;
- the runtime operation has a concrete `hostFn?` result;
- `validateModule` returns `.ok ()`;
- `resolveHosts` returns `.malformedExternalImport 1 `voidExternal`.

## Expected behavior

Every valid source external import should be accepted by `resolveHosts` after
successful symbolic validation, even when the external declaration is
zero-result.

## Actual behavior

`ExternalTypes.signature` maps `void` to an empty result array, and
`validateImportPrefix` accepts that signature. `Concrete.resolveImports`
requires `sourceImport.signature.results[0]?`, so resolution fails at the
external's positional import index.

## Semantic impact

Resolver success cannot be proved for all validator-accepted modules with
otherwise-resolvable runtime operations and arbitrary valid externals. In
particular, the failure is admitted by the current compiler's supported
declaration and lowering path.

## Classification and triage

This is a concrete resolver and symbolic-validator contract mismatch. The
resolver represents external hosts with one result kind, while the symbolic
ABI represents `void` with no results.

## Workaround

No resolver workaround was applied. A proof that consumes successful
resolution must state the one-result condition for each external import as a
residual until the resolver contract is revised.

## Resolution and regression

Unresolved.
