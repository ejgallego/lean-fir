---
id: FIR-BUG-wasm-none-external-import-name-collision
status: fixed
classification: compiler
lean-toolchain: leanprover/lean4:v4.37.0-rc2
lean-revision: 97c12b4b3a30da846df0acb6ea9bedffa21428ea
phase: wasm
pass: none
discovered-by: invariant-check
first-seen: 2026-12-24
reproduction: Fir/Compiler/ContractProbes.lean
regression: Fir/Compiler/ContractProbes.lean
---

# Summary

Two distinct supported external declaration names can lower to the same
`lean.extern` item name, so generated-module validation rejects a program that
passes the hosted backend's source and support checks.

## Minimal reproduction

Use the structurally distinct names

```lean
Name.str .anonymous "a».b"
Name.str (Name.str .anonymous "a»") "b"
```

The current `Name.toString` implementation renders both names as `a».b`;
Lean documents that names containing `»` need not round-trip. Put each name on
an extern declaration with a known nullary `tobject` type, alongside one
accepted nullary code entry, and request only that entry. Give the entry
`.closedLazy` metadata and the externs `.simpleGround` metadata. Both extern
declarations satisfy `WasmSupported`.

## Exact commands

The compiler contract probes retain the lowering fixture. Use the
worktree's Lake cache environment to build it.

```sh
lake build Fir.Compiler.ContractProbes
```

The name-level collision is also guarded in `Fir/Wasm/Symbol.lean`.

## Expected semantics

Distinct source declaration names must map to distinct external import item
names, allowing lower output to pass `validateModule` and the hosted backend to
reach adaptation and export lookup.

## Actual behavior

`Fir.Wasm.lower` succeeds. The subsequent validation in
`TailCall.eliminateDirectSelfCalls` rejects the generated module with
`duplicateImportName "lean.extern" "a».b"`. Therefore the hosted backend's
compile step returns an error before adaptation or lookup. The test backend's
adapter accepts every module and its lookup returns every requested export, so
neither later stage causes the failure.

## Proof or differential evidence

On the assigned worktree at `fb5a9d19d`, executable Lean evaluation confirmed
the module checker succeeds, the program is Wasm-supported, lowering returns
`.ok`, generated-module validation reports the duplicate import, and hosted
compile returns an error. This is executable evidence. Reduction of the
original display spelling reaches the opaque `String.Internal.contains`
primitive used by `Name.escapePart`.

## Semantic impact

The general hosted `Covers` claim is false for this concrete admitted input
until external names are encoded injectively. The same spelling boundary is
used before binary encoding, so the source compiler must repair names before
either backend consumes the lowered module.

## Classification and triage

The source names are structurally unequal and each is a separate extern.
The failure arises when the compiler gives the imports identical names.

## Workaround

None required.

## Upstream tracking

none

## Resolution and regression

Commit `d4b4afc4f` constructs item names with `Symbol.spelling` and proves
`externalImport_name_inj` for all successful external imports. The contract
probe now passes validation and tail-call elimination. In a separate replay
of the same program, Talos also accepted both imports and resolved the
requested `zero` export at the first definition index.
