---
id: FIR-BUG-wasm-tailcall-fallthrough-stack-validation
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

The tail-call pass wraps a rewritten function body in a synthetic loop. A
valid function may also have a normal fallthrough path that leaves its result
on the operand stack. The synthetic loop requires fallthrough to return to its
entry stack, so the transformed function is rejected.

## Minimal reproduction

The function has one `uint32` parameter and one `uint32` result. Its true
branch falls through with an empty stack, its false branch returns a direct
self-tail call result, and the final constant is the function's normal
fallthrough result:

```lean
body := [
  .localGet arg,
  .i32Eqz,
  .ifElse [] [.localGet arg, .call (.declaration `f), .ret],
  .i32Const .uint32 0]
```

## Exact commands

In a one-function module defining and exporting `f`, evaluate:

```lean
#eval (Fir.Wasm.validateModule module).isOk
#eval match Fir.Wasm.Emit.TailCall.eliminateDirectSelfCalls module with
  | .ok _ => "ok"
  | .error message => message
```

Observed output is `true` and:

```text
tail-call output module is invalid: Fir.Wasm.SymbolicError.stackMismatch `f [] [Fir.Wasm.AbiKind.uint32]
```

The executable witness was evaluated at
`.deps/tmp/tailcall_loop_fallthrough_counterexample.lean`.

## Expected semantics

For an input accepted by `validateModule`, output validation should succeed.
The transformed function's normal fallthrough must retain the original
function-result behavior.

## Actual behavior

`rewriteFunction` wraps the transformed body in `.loop loopLabel body`. The
validator requires a loop body's normal fallthrough stack to equal the loop
entry stack `[]`, but the valid original body ends with `[.uint32]` on its
normal return path.

## Proof or differential evidence

The witness satisfies `validateModule module = .ok ()`; with the `.usize`
constant mismatch repaired, the checked pass rejects it with the exact stack
mismatch above. This is a separate whole-pass counterexample from the
`usize` local-initializer defect. Whether the lowerer emits this shape under
its supported domain is a separate obligation.

## Semantic impact

A valid symbolic function with one recursive tail and one implicit return
can fail compilation. The witness rules out a general preservation theorem
for the original pass even if the current lowerer makes every return explicit.

## Classification and triage

The pass must preserve function-level fallthrough return semantics when it
adds the synthetic loop. The failure is independent of local initialization
types and the lowerer's source-domain contract.

## Workaround

none

## Upstream tracking

none

## Resolution and regression

`rewriteFunction` now appends `.ret` to the transformed body inside the
synthetic loop. This makes an original normal fallthrough return explicit and
keeps the loop body's normal exit stack empty. The
`fallthroughExampleModule` regression in `Fir/Wasm/Emit/TailCall.lean` checks
that the original module validates, one call is rewritten, and the output
validates.
