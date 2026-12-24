---
id: FIR-BUG-wasm-none-tailcall-usize-local-validation
status: fixed
classification: compiler
lean-toolchain: leanprover/lean4:v4.37.0-rc2
lean-revision: 97c12b4b3a30da846df0acb6ea9bedffa21428ea
phase: wasm
pass: Fir.Wasm.Emit.TailCall.eliminateDirectSelfCalls
discovered-by: invariant-check
first-seen: 2026-12-24
reproduction: Fir/Wasm/Emit/TailCall.lean
regression: Fir/Wasm/Emit/TailCall.lean
---

# Summary

The checked direct self-tail-call pass rejects a symbolically valid module
when it must reinitialize a read-before-write `usize` local. `zeroValue .usize`
emits an i64 constant, but the Wasm32 ABI and validator classify `usize` as
i32.

## Minimal reproduction

Use a function with one `usize` parameter, one `usize` local, no results, and
this body:

```lean
[
  .localGet scratch,
  .localSet arg,
  .localGet arg,
  .call (.declaration `f),
  .ret]
```

The function is a valid direct self-tail call. Reading `scratch` before any
write makes `localInitializations` include it in the restart sequence.

## Exact commands

With the declarations above wrapped in a one-function module exporting `f`,
run:

```lean
#eval (Fir.Wasm.validateModule module).isOk
#eval match Fir.Wasm.Emit.TailCall.eliminateDirectSelfCalls module with
  | .ok _ => true
  | .error _ => false
#eval match Fir.Wasm.Emit.TailCall.eliminateDirectSelfCalls module with
  | .ok _ => "ok"
  | .error message => message
```

Observed output is `true`, `false`, and:

```text
tail-call output module is invalid: Fir.Wasm.SymbolicError.invalidConstant `f (Fir.Wasm.AbiKind.usize) (Fir.Wasm.ValueType.i64)
```

The executable witness was evaluated at `.deps/tmp/tailcall_usize_counterexample.lean`.

## Expected semantics

For a module accepted by `validateModule`, the checked tail-call pass should
return a module that also passes `validateModule`.

## Actual behavior

The pass returns `error "tail-call output module is invalid: ...invalidConstant
`f usize i64"`. `Fir.Wasm.AbiKind.valueType` maps `usize` to `i32`, while the
pass's `zeroValue .usize` constructs `.i64Const .usize 0`.

## Proof or differential evidence

The counterexample satisfies `validateModule module = .ok ()`, and the exact
pass call above returns the stated output-validation error. It therefore
refutes general valid-input-to-successful-output preservation for this pass.

## Semantic impact

Compilation fails for valid modules containing a transformed self-tail call
and a read-before-write `usize` local. Whether `Fir.Wasm.lower` can emit this
shape under the current Tier 1 supported domain is a separate lowerer
preservation obligation.

## Classification and triage

This is a Wasm32 symbolic tail-call rewrite defect. The mismatch is local to
the inserted restart initializer: `AbiKind.usize.valueType = .i32`, but
`zeroValue .usize` emits `i64Const`. Any correction should retain validation of
both input and transformed output.

## Workaround

none

## Upstream tracking

none

## Resolution and regression

`zeroValue .usize` now emits `.i32Const .usize 0`, matching
`AbiKind.valueType .usize = .i32`. The `usizeExampleModule` regression in
`Fir/Wasm/Emit/TailCall.lean` establishes that the original module validates,
the pass rewrites one self-tail call, and the checked output validates.
