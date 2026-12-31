---
id: FIR-BUG-contract-erased-object-projection
status: fixed
classification: wasm-adapter
lean-toolchain: leanprover/lean4:v4.37.1
lean-revision: 6be762c4573d467cf3159beda61a8e74cc269a36
phase: wasm
pass: none
discovered-by: differential
first-seen: 2026-12-30
reproduction: bugs/repro/ErasedProjection.lean
regression: bugs/repro/ErasedProjection.lean
---

# Summary

A successful erased object projection can return a tagged word. The source
canonicalizes an immediate to erased when binding the projection. The resident
helper loads the original word and returns it unchanged.

## Minimal reproduction

Start with an empty heap and one tagged argument, payload 4 (word 9).
Allocate a constructor with that argument as its only object field. Bind
`oproj 0` to an erased local and return it at erased type. As a control,
use tagged for both types. The index is in bounds and both source runs
terminate normally.

## Exact commands

From the repository root with the usual FIR Lake cache environment, run

```sh
lake build Fir.Compiler.Contract Fir.Compiler.Unrefined
lake env lean bugs/repro/ErasedProjection.lean
node -e 'for (const ty of ["tagged", "erased"]) {
  const bytes = require("node:fs").readFileSync(".deps/erased-projection/" + ty + ".wasm")
  const instance = new WebAssembly.Instance(new WebAssembly.Module(bytes), {})
  console.log(ty, "binary word", instance.exports.project(9))
}'
```

## Expected semantics

`Spec.continueLet` uses `checkedValue`. Tagged 4 has no location, so the
erased binding succeeds with `.erased`. The top-level observation is erased.
`SpecValueRel.erased` requires word 0 for every address map. The tagged
control should return 9.

## Actual behavior

At `9783432ed` the source words are 9 (tagged) and 0 (erased). Node returns 9
from both binaries produced by `compileBinaryArtifact`.

## Proof or differential evidence

Both pass `checkModule` and `Unrefined.unrefined` with an empty init order,
the three checks in the draft `CompilerStatement.Format` at `8d56dee15`.
`Check.letDecl` permits an object-field result for an object projection.
`RuntimeOp.abiWellFormed` permits the erased kind. In
`Fir/Wasm/Emit/ResidentRuntime.lean`, `objectProjectionFunction` selects
`wordProjection`, whose `i32Load` flows to the return without conversion.

## Semantic impact

The two returned words cannot satisfy the draft `Returns` for this run.
This tests the translation and result relation. It does not construct all
host and start witnesses for a formal refutation of `Correct`, or show that
the existing ownership certificate accepts the program.

## Classification and triage

The discrepancy concerns the erased result of a constructor projection.
The program has no host calls, closures or caches. Changing private call
conditions alone cannot align these returns.

## Workaround

None applied.

## Upstream tracking

Local FIR issue.

## Resolution and regression

Fixed in the source rules. `Spec.Check.letDecl` lets only an erased value or a
direct call give a variable the erased or void type (`mayErase`), so the program
above is no longer accepted. The compiler is unchanged and still compiles it.

- Tested: the reproduction checks that the tagged control is accepted and that the
  erased case is refused. `bugs/repro/ErasedBox.lean` does the same for a boxed
  small number, which had the same disagreement.
- Tested: Lean's own `toImpure` and `explicitBoxing` on the stored code of all of
  `import Lean` (309,090 declarations) give an erased or void type to no closure
  call, no box and no other instruction, except 65 direct calls. The other passes
  were read in part and not run.
- An erased direct call is still accepted. Those we tried were refused by the
  compiler (`FIR-BUG-wasm-none-erased-call-result-returned`).
