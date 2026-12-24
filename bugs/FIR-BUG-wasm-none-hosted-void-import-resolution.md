---
id: FIR-BUG-wasm-none-hosted-void-import-resolution
status: fixed
classification: wasm-adapter
lean-toolchain: leanprover/lean4:v4.37.0-rc2
lean-revision: d5cb44133a2bbe5e75869fb5a51f4326540a41e6
phase: wasm
pass: none
discovered-by: invariant-check
first-seen: 2026-12-24
reproduction: integration/talos/FirTalos/HostedReadResolver.lean
regression: integration/talos/FirTalos/HostedReadResolver.lean
---

# Summary

The symbolic validator accepts a zero-result external import that the concrete
host resolver rejects.

## Minimal reproduction

Add an `.extern` declaration with `type := LCNF.ImpureType.void` to the
supported `Fir.Wasm.supportedScalarProjectionProgram`, then lower it with the
production `Fir.Wasm.lower`. The generated module has one supported
`.scalarProj` runtime import followed by the external import, whose signature
has zero results.

## Exact commands

From the repository root, run the Talos setup and focused module build:

```sh
make talos-setup
cd .deps/talos-434/project
lake build +FirTalos.HostedReadResolver
```

The tracked `#guard` regression in the resolver module checks both validation
success and the exact resolver error.

## Expected semantics

Validated external imports should be resolvable by the hosted resolver for the
supported ABI shapes. A zero-result external is accepted by the symbolic
validator and should have a corresponding concrete host representation.

## Actual behavior

`ExternalTypes.signature` maps `void` to an empty result array, and
`validateImportPrefix` accepts that signature. `Concrete.resolveImports`
requires a result kind at index zero and returns
`.malformedExternalImport 1 `voidExternal`.

## Proof or differential evidence

The executable regression in
`integration/talos/FirTalos/HostedReadResolver.lean` confirms that the combined
program is supported, production lowering emits one `.scalarProj` runtime
operation with a host, `validateModule` returns `.ok ()`, and `resolveHosts`
returns `.malformedExternalImport 1 `voidExternal`.

## Semantic impact

Resolver success cannot be proved for every validator-accepted module with
otherwise resolvable runtime operations and arbitrary valid external imports.
The current proof contract must keep the one-result external condition as a
residual until the resolver can handle zero-result imports.

## Classification and triage

This is a concrete resolver and symbolic-validator contract mismatch. The
resolver represents external hosts with one result kind, while the symbolic
ABI represents `void` with no results.

## Workaround

none

## Upstream tracking

none

## Resolution and regression

Fixed. `FirTalos.Concrete.externalVoidFn` and `resolveImports` now support
validated zero-result (`void`) external imports alongside single-result
external imports, `resolveHosts_ok_of_validated` discharges resolution for
every validated module without an external-result-count premise, and
`FirTalos.ReadResolverProbe` in
`integration/talos/FirTalos/HostedReadResolver.lean` verifies successful
resolution of `voidExternal`.
