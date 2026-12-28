---
id: FIR-BUG-wasm-none-private-float-add-refusal
status: confirmed
classification: fir-semantics
lean-toolchain: leanprover/lean4:v4.37.1
lean-revision: 6be762c4573d467cf3159beda61a8e74cc269a36
phase: wasm
pass: none
discovered-by: refinement-proof
first-seen: 2026-12-28
reproduction: bugs/repro/FloatAddRefusal.lean
regression: bugs/repro/FloatAddRefusal.lean
---

# Summary

An accepted private call to `Float.add` returns 3.0 in the binary while
`scalarPrimitives` gives a defined source failure. This breaks the refinement
clause of `Correct binaryModel scalarPrimitives` at `8b6b7fa41`.

## Minimal reproduction

The [replay](repro/FloatAddRefusal.lean) exports a single wrapper called
`zero`. It applies a private external declaration of type
`Float → Float → Float` to its two arguments and returns the result.
The inputs are 1.0 and 2.0. Both heaps start without live objects.

## Exact commands

Run from the worktree root.

```sh
mkdir -p .deps/tmp
export TMPDIR="$PWD/.deps/tmp"
export LAKE_CACHE_DIR="$(bash scripts/fir-lake-cache-path.sh)"
export LAKE_ARTIFACT_CACHE=true LAKE_RESTORE_ARTIFACTS=true
lake build Fir.Compiler.ContractProbes Fir.Compiler.PrimitiveHost
make talos-setup
lake -d .deps/talos-434/project build FirTalos.Binary.BinaryModel
lake -d .deps/talos-434/project env lean --root=bugs/repro --run bugs/repro/FloatAddRefusal.lean
node -e "WebAssembly.instantiate(require('fs').readFileSync('.deps/FloatAddRefusal.wasm')).then(({instance}) => require('node:assert/strict').equal(instance.exports.zero(1, 2), 3))"
```

## Expected semantics

The [scalar table](../Fir/Compiler/PrimitiveTable.lean) has no entry for
`Float.add`. Given the well-typed request, `leafMeaning` refuses with
`unsupported arguments`. The source reaches `definedFail` with that
external refusal at step 7. A normal return cannot refine this behavior.

## Actual behavior

The [resident implementation](../Fir/Wasm/Emit/ResidentFloat.lean) emits
`f64.add`. The decoded module has no imports. Talos returns the bits
`0x4008000000000000` with no report overflow. V8 returns 3 on the same
bytes. These operands and their sum are exactly representable.

## Proof or differential evidence

`#guard FloatProbe.replay` evaluates admission, the source failure, actual
compilation, export lookup, decoding, the report bound, the emitted fragment
check and the return. Separate guards pin the exact refusal and the coverage
exclusion. The kernel checks `FloatProbe.not_correct` **assuming**
`FloatProbe.replay = true`. The closed equality is evaluated by Lean's
executable checker. The implication uses only `propext`, `Classical.choice`
and `Quot.sound`.

The proof supplies related hosts, a legal input and a concrete related start.
It applies `ArtifactRefines.allRelatedRefine` to the observed return.
Source determinism forces the matching behavior to be a defined failure,
which contradicts refinement.

## Semantic impact

`Correct` quantifies over every successful compilation of an accepted entry
with the required public imports and related hosts. Private calls satisfy
the public-import condition here. The separate `Covers` theorem can exclude
the signature via `residentExtern`. That exclusion has no effect on this
counterexample. No headroom, exhaustion or host allocation premise is needed.
The example says nothing about a theorem using a different primitive table.

## Classification and triage

The defect is a disagreement between the source meaning and the operations
the binary compiler can install. At `0ce69e6aa` a separate
differential sampled every declaration in `ResidentFloat.externalDeclarations`
whose signature involves a float. Each private wrapper used the declared
signature from `expectedSignature?`, passed ownership checking and compiled
to a validated module with no imports. The source refused all 16 calls with
`unsupported arguments` at step 7.

| Calls in order | Inputs | V8 returns in order |
| --- | --- | --- |
| `UInt64.toFloat` | 1 as UInt64 | 1.0 |
| `Float.ofModel`, `Float.ofBits` | 0x3ff0000000000000 as UInt64 | 1.0, 1.0 |
| `Float.add`, `sub`, `mul`, `div` | 1.0, 2.0 | 3.0, −1.0, 2.0, 0.5 |
| `Float.beq`, `decLt`, `decLe` | 1.0, 2.0 | 0, 1, 1 |
| `Float.neg`, `abs`, `sqrt`, `floor` | 1.0 | −1.0, 1.0, 1.0, 1.0 |
| `Float.round`, `Float.toUInt64` | 1.0 | 1.0, 1 as UInt64 |

Only the two declarations in the last row have `residentExtern = true`.
They illustrate why filtering to supported signatures alone cannot align
the source and resident tables. The Lean implication above covers only
`Float.add`. The remaining rows are differential observations. A general
repair needs a source meaning and a refinement argument for each operation,
including a policy for NaN results where applicable.

## Workaround

None. Changing only the coverage inventory leaves this case unchanged.

## Upstream tracking

Local FIR contract issue.

## Resolution and regression

Open. After a repair, retain the accepted wrapper and independent engine
check, and replace the refusal check with agreement on the returned value.
