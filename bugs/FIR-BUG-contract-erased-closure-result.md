---
id: FIR-BUG-contract-erased-closure-result
status: confirmed
classification: wasm-adapter
lean-toolchain: leanprover/lean4:v4.37.1
lean-revision: 6be762c4573d467cf3159beda61a8e74cc269a36
phase: wasm
pass: none
discovered-by: differential
first-seen: 2026-12-30
reproduction: bugs/repro/ErasedClosureResult.lean
regression: none
---

# Summary

An indirect call to a tagged identity function succeeds in the source
when its result is bound to an erased local. The compiled call runs into
`unreachable`. This example contains no object projection.

## Minimal reproduction

Start with an empty heap and tagged 4. Form a closure for the unary
identity function `echo` with no fixed arguments. Apply it to the input,
bind the result at erased type and return it. For the control, use tagged
as the type of the binding and the entry result.

## Exact commands

With the usual FIR Lake cache environment, run

```sh
lake build Fir.Compiler.Contract Fir.Compiler.Unrefined
lake env lean bugs/repro/ErasedClosureResult.lean
node -e 'for (const ty of ["tagged", "erased"]) {
  const bytes = require("node:fs").readFileSync(".deps/erased-closure/" + ty + ".wasm")
  const instance = new WebAssembly.Instance(new WebAssembly.Module(bytes), {})
  try { console.log(ty, "binary word", instance.exports.applyEcho(9)) } catch(e) { console.log(ty, e.message) }
}'
```

## Expected semantics

Both source calls return normally. The tagged control represents payload 4
as word 9. On the other path `continueLet` uses `checkedValue` to turn
that immediate into erased, represented by word 0.

## Actual behavior

At `9783432ed`, Node returns 9 on the control and reports `unreachable` on
the erased binding.

## Proof or differential evidence

Both pass the three conditions in `CompilerStatement.Format` at `a8c017fb2`
and compile with `compileBinaryArtifact`. The source check for `.fvar`
in `Spec.Check.letDecl` permits erased as an object field. In
`Fir/Wasm/Lower.lean`, `compileClosureCandidateAt` rejects the tagged result
at an erased site. `needsApply` requires an object-like result, which
excludes erased. The default of `compileClosureFallback` is unreachable.

## Semantic impact

Changing the admission of `.oproj` alone leaves this defined source return
uncovered. The experiment checks the draft format and the execution paths.
It makes no claim that the original ownership check accepts this example
or that Lean emits it.

## Classification and triage

The semantics of indirect result binding and the available dispatch rows
need to agree. The named-call result check already rejects this combination
at compilation.

## Workaround

None applied.

## Upstream tracking

Local FIR issue.

## Resolution and regression

Open. Resolve the admitted result kinds or implement the missing conversion.
Keep the tagged control and test the erased case independently of projections.
