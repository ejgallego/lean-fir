---
id: FIR-BUG-wasm-none-hosted-export-name-collision
status: fixed
classification: compiler
lean-toolchain: leanprover/lean4:v4.37.0-rc2
lean-revision: 97c12b4b3a30da846df0acb6ea9bedffa21428ea
phase: wasm
pass: none
discovered-by: invariant-check
first-seen: 2026-12-24
reproduction: integration/talos/FirTalos/Adapter.lean
regression: integration/talos/FirTalos/HostedBackend.lean
---

# Summary

The hosted compiler can lose the distinction between two different Lean
function names at the Talos export boundary.

## Minimal reproduction

Copy `Fir.Compiler.ContractProbes.constDecl` twice. Give the copies the names
`Name.mkSimple "a».b"` and `Name.str (Name.mkSimple "a»") "b"`. Both names
print as `a».b`. Use a closed, lazy module with those two declarations and
request the two entries once each.

## Exact commands

Run `make talos-setup`, then use the local Lake environment with
`lake -d .deps/talos-434/project build FirTalos.Correctness.Exports Fir.Compiler.ContractProbes`.
In a Lean file importing those modules, run the following probe with
`lake -d .deps/talos-434/project env lean`.

```lean
open Lean Fir.LeanIR Fir.Compiler.Contract Fir.Compiler.ContractProbes Fir.Wasm
def names : Array Name := #[.mkSimple "a».b", .str (.mkSimple "a»") "b"]
def p : ImpureProgram := ⟨names.map fun n => {constDecl with name := n}⟩
def m := Spec.Module.ofProgram p fun _ => {initClass := .closedLazy}
#eval (Spec.checkTier1Ownership .bits32 m names[0]!).isOk
#eval supportedProgram p
#eval names.toList.eraseDups.length
def probe : Except String String := do
  let source ← lowerWithTailCalls p
  let routed ← Emit.CachedExport.route source names
  let t ← (FirTalos.adapt routed).mapError reprStr
  return s!"{t.wasmModule.exports.map (·.name)}"
#eval probe
```

## Expected semantics

The two distinct requests should resolve to distinct function indices.

## Actual behavior

At `7e4d23eda` the checks return true, true and 2. Lowering, validation and
cache routing succeed, but the default adapter produces a duplicate export
name and Talos correctly rejects it.

## Proof or differential evidence

The two names are structurally distinct. The `SupportedEntries` membership,
code and uniqueness conditions hold. Neither function calls an external.

## Semantic impact

Using the display spelling directly in the hosted backend makes `Covers`
false. It would also make source lookup ambiguous if validation were skipped.

## Classification and triage

The producer and its lookup client must agree on an injective export spelling.
Binary decoding must still use the wire names that were actually emitted.

## Workaround

None.

## Upstream tracking

None.

## Resolution and regression

Commit `ab4e46521` lets the hosted compiler specify `Symbol.spelling`.
The adapter lookup theorem now applies to any export spelling. Replaying
the probe with `FirTalos.adapt routed Symbol.spelling` yields two different
export names, and lookup with the same spelling resolves indices 1 and 2.
The default rendering retains the original binary round-trip behavior.
The hosted backend now selects the injective spelling at both boundaries.

`integration/talos/FirTalos/HostedBackend.lean` contains a `#guard` that
compiles equivalent declarations with the colliding names through
`hostedBackend.compile`, checks that both actual exports resolve to distinct
indices, and checks that each result retains its original source-map origin.
