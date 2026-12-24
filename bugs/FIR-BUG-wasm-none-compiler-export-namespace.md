---
id: FIR-BUG-wasm-none-compiler-export-namespace
status: fixed
classification: compiler
lean-toolchain: leanprover/lean4:v4.37.0-rc2
lean-revision: 97c12b4b3a30da846df0acb6ea9bedffa21428ea
phase: wasm
pass: none
discovered-by: invariant-check
first-seen: 2026-12-24
reproduction: Fir/Compiler/Contract.lean
regression: Fir/Compiler/ContractProbes.lean
---

# Summary

The binary compiler admits source entry names that collide with its linear
memory export, allocator exports or panic helpers.

## Minimal reproduction

Rename the sole declaration in `ContractProbes.constMod` to `memory`.
Request this entry exactly once. The function is nullary, closed and
returns the constant zero. It has no externals.

## Exact commands

Run `lake build Fir.Compiler.ContractProbes`. In a Lean file importing
`Fir.Compiler.ContractProbes`, evaluate the following with `lake env lean`.

```lean
open Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Wasm
def probe : Spec.Module :=
  Spec.Module.ofProgram ⟨#[{ContractProbes.constDecl with name := `memory}]⟩
    (fun _ => {initClass := .closedLazy})
#eval (Spec.checkTier1Ownership .bits32 probe `memory).isOk
#eval supportedProgram probe.program
#eval (compileBinary probe.program #[`memory]).map ByteArray.size
```

## Expected semantics

`Covers` requires an artifact for the accepted and supported entry.
The function and memory need distinct binary export names.

## Actual behavior

At `2e3338c15` the first two checks return true, but linking fails with
`duplicateExport memory`. The equivalent `plain` program emits 947 bytes.

## Proof or differential evidence

The singleton export array has no duplicates and names a code declaration,
so `SupportedEntries` holds. The additional binary restrictions concern
externals and are vacuous here. `fir_heap_frontier` and
`fir_heap_set_frontier` cause duplicate policy exports.
`fir_panic_report_reset` and `fir_panic_report_append` hit the reserved
declaration check during panic instrumentation.

## Semantic impact

These functions never reach the decoder. No choice of export lookup can
give a `CompiledArtifact` when the preceding compilation fails.

## Classification and triage

The compiler generates the colliding names. The linker correctly rejects
duplicate exports and the support predicate allows these source names.

## Workaround

None.

## Upstream tracking

None.

## Resolution and regression

Commit `5e7552680` gives source declarations injective binary spellings
outside the allocator, panic and memory namespaces. The binary compiler
rewrites references and the lookup paths use the same mapping. The
supported domain is unchanged.

`ContractProbes.lean` checks the five singletons and a caller of a cached
declaration in the reserved namespace. A Node WebAssembly run also called
nine colliding or ordinary entries twice each, yielding tagged zero on
every call. The runtime exports and memory were present and the module
had no imports.
