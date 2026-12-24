---
id: FIR-BUG-wasm-tailcall-unreachable-return-stack
status: confirmed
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

Appending `.ret` unconditionally to a function body wrapped in a synthetic
tail-call loop can make emitted Wasm invalid. The symbolic validator tracks
some all-terminating structured paths as having no fallthrough, but Wasm's
binary validation can still require a result value at the loop body's final
return.

## Minimal reproduction

An input function returns one value and has an `ifElse` whose branches both
terminate: one branch returns and the other is rewritten to branch back to the
synthetic loop. The transformed body must not add a return after that
all-terminating `ifElse`.

The package reproduction is `integration/talos/artifact/package-pretty-format.sh`
on the integrated `overnight/integration` head `b1ee0beba`. The generated Wasm
grew from 84,002 to 84,006 bytes after the unconditional return change.

## Exact commands

At `b1ee0beba`, run the following with the worktree's Lake environment.

```sh
mkdir -p .deps/review/pretty
bash integration/talos/artifact/package-pretty-format.sh "$PWD/.deps/review/pretty"
```

## Proof or differential evidence

Node rejects the generated module with:

```text
WebAssembly.Module(): Compiling function #3 failed: expected 1 elements on the stack for return, found 0 @+19169
```

The log is
`.worktrees/overnight-integration/.deps/review/integration2a/pretty.log`; the
generated module is
`.worktrees/overnight-integration/integration/talos/artifact/_build/source-pretty-format-trace-resident-closed.wasm`.

## Expected semantics

The pass should make the original implicit function return explicit only on
paths that genuinely fall through to the function boundary. All-branch
returns and loop restarts should remain terminating paths.

## Actual behavior

The pass appended `.ret` after every rewritten function body. The binary
validator then reached that return with an empty operand stack where the
function required one result.

## Semantic impact

The generated package fails to instantiate, so no invocation can run.

## Classification and triage

This concerns the distinction between symbolic fallthrough and Wasm binary
stack validation after structured control. It is separate from the
`usize` initializer bug and the valid-input symbolic loop-stack mismatch.

## Workaround

none

## Resolution and regression

`rewriteFunction` now appends `.ret` only when
`functionBodyFallsThrough` reports a reachable normal fallthrough. That flag
comes from `analyzeInstructions` on the original function body. The
`exampleFunction` regression checks the all-terminating return/restart shape
does not append `.ret`. The `fallthroughExampleFunction` guard checks a genuine
fallthrough path does append it and the symbolic output validates. The focused
Lean build passes. The package-level Node validation remains pending.

## Upstream tracking

none
