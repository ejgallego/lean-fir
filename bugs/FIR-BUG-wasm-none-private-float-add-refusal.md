---
id: FIR-BUG-wasm-none-private-float-add-refusal
status: fixed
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

At `8b6b7fa41` an accepted private call to `Float.add` returned 3.0 in
the binary while `scalarPrimitives` gave a defined source failure. The
original counterexample to refinement is preserved at `ffc37578c`.
Both sides now return 3.0. The source repair alone preserved the bytes.
A [separate NaN fix](FIR-BUG-wasm-none-numeric-nan-bits.md) subsequently
changed the numeric helpers.

## Minimal reproduction

The [replay](repro/FloatAddRefusal.lean) exports a single wrapper called
`zero`. It applies a private external declaration of type
`Float → Float → Float` to its two arguments and returns the result.
The inputs are 1.0 and 2.0. Both heaps start without live objects.

## Exact commands

Run the positive regression from the worktree root. For the historical
negative replay, use the commands in the card at `ffc37578c`.

```sh
mkdir -p .deps/tmp
export TMPDIR="$PWD/.deps/tmp"
export LAKE_CACHE_DIR="$(bash scripts/fir-lake-cache-path.sh)"
export LAKE_ARTIFACT_CACHE=true LAKE_RESTORE_ARTIFACTS=true
lake build Fir.Compiler.ContractProbes Fir.Compiler.FloatProbes
make talos-setup
lake -d .deps/talos-434/project build FirTalos.Binary.FloatReplay
lake -d .deps/talos-434/project env lean --root=bugs/repro --run bugs/repro/FloatAddRefusal.lean
node -e "WebAssembly.instantiate(require('fs').readFileSync('.deps/FloatAddRefusal.wasm')).then(({instance}) => require('node:assert/strict').equal(instance.exports.zero(1, 2), 3))"
```

## Expected semantics

The [scalar table](../Fir/Compiler/PrimitiveTable.lean) originally had no entry for
`Float.add`. Given the well-typed request, `leafMeaning` refused with
`unsupported arguments`. The source reached `definedFail` with that
external refusal at step 7. A normal return cannot refine this behavior.

## Actual behavior

The [resident implementation](../Fir/Wasm/Emit/ResidentFloat.lean) emits
`f64.add`. The decoded module has no imports. Talos returns the bits
`0x4008000000000000` with no report overflow. V8 returns 3 on the same
bytes. These operands and their sum are exactly representable.

## Proof or differential evidence

At `ffc37578c` the following checks demonstrated the failure.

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

None needed. The coverage predicate is unchanged.

## Upstream tracking

Local FIR contract issue.

## Resolution and regression

The [shared registry](../Fir/LeanIR/FloatPrimitives.lean) carries a typed
source operation for every scalar float helper. Its shape determines the
leaf decoder and the resident ABI. The emitter proves that its implementation
has the registered name and signature and is installed. Talos consumes that
same inventory. [Float replies](../Fir/Compiler/FloatMeaning.lean) are proved
total for arbitrary input bits with the specified shape and owned result.
`FloatProbe.one_plus_two` proves the concrete response on every heap and world.

[Source trials](../Fir/Compiler/FloatProbes.lean) and
[decoded runs](../integration/talos/FirTalos/Binary/FloatReplay.lean) use
Lean's impure signatures. They check 21 operand pairs per operation, including
signed zero, subnormals, infinities, NaNs, saturation and rounding boundaries.
The source uses Lean 4.37.1's `Float.Model` for arithmetic and comparisons.
For the opaque `floor` and `round` externs it rounds the unpacked significand
using integer division and remainder. Raw bit casts and sign operations
preserve payloads at the FIR lane boundary, as required by the resident
bit-level operations. Lean's native `Float.toBits` canonicalizes NaNs. It
cannot serve as a raw-payload oracle.

The [helper proof](../integration/talos/FirTalos/Binary/FloatBridge.lean)
consumes totality of the independent Talos specification. Given an installed,
adapted helper and positive memory pages, `installed` proves termination and
an unchanged store for all registered argument bits. For the two bit casts,
negation and absolute value, `raw_agreement` additionally connects the source
reply, private scalar target on a represented heap, and the exact helper result.
It uses FIR's bit-level observation of a lane.

These checks resolve the missing-meaning failure. The all-input equivalence
of Lean's numeric model and Talos's independent IEEE arithmetic remains a
proof obligation. `LinkerFloat.FloatFollows` still states the host premise.
