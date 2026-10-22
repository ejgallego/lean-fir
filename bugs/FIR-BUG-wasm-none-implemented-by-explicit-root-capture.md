---
id: FIR-BUG-wasm-none-implemented-by-explicit-root-capture
status: candidate
classification: compiler
lean-toolchain: leanprover/lean4:v4.35.0
lean-revision: eb6cafb7290e8bd5f2937522d8d804f58f02bafc
phase: wasm
pass: none
discovered-by: invariant-check
first-seen: 2026-10-22
reproduction: Fir/Compiler/LCNF.lean
regression: none
---

# Summary

A fresh final-LCNF capture with an explicit `implemented_by` source dependency
prints a `collectUsedDecls` panic for that original root, nevertheless returns an
artifact, and exits successfully. This was found before either closure-flow
checker ran; it is not evidence of a difference between the old and totalized
closure-flow traversal.

## Minimal reproduction

Run this command in a fresh Lean module on the final-4.35 development base:

```lean
import Fir.Compiler.LCNF
import Fir.Validation.Corpus
import Lean.Elab.Command

open Lean Elab Command

run_cmd do
  let artifact ← liftCoreM <| withoutModifyingEnv <|
    Fir.Compiler.Lcnf.compileEntry
      ``Fir.Validation.Corpus.Source.cachedSharedStringDagAcrossEffect
      #[``Fir.Validation.Corpus.Source.cachedSharedStringOwner,
        ``Fir.Validation.Corpus.Source.makeTransientCachedStringAliases,
        ``Fir.Validation.Corpus.Source.record]
  logInfo s!"captured {artifact.program.decls.size} declarations"
```

## Exact commands

After placing the reproduction in a worktree-local ignored probe file:

```sh
lake env lean .deps/closure-flow-interface-20261022/RecordCapture.lean
```

Use the ordinary worktree cache environment from `AGENTS.md`. The retained
local log is `.deps/closure-flow-interface-20261022/record-capture.log`.

## Expected semantics

Capture should either resolve every requested root (including an appropriate
implementation substitution) or reject the request explicitly. A successful
process exit should not conceal a failed declaration-collection lookup.

## Actual behavior

The fresh process reports `captured 11 declarations` and a panic at
`Lean.Compiler.LCNF.EmitUtil:42:8`: no declaration or signature was found for
`Fir.Validation.Corpus.Source.record`. The process exits with status zero.
`Source.record` is annotated with `implemented_by NativeEffects.recordImpl`.

## Proof or differential evidence

The fresh-process probe imports no closure-flow module. The same panic occurs
when capturing this root set in the broader compatibility harness. No checker
comparison from that capture is counted as clean evidence.

## Semantic impact

No executed application mismatch is established. Declaration completeness and
the correct policy for explicit replaced roots require investigation; an exit
code alone is insufficient evidence that this capture was operationally clean.

## Classification and triage

Candidate compiler/capture boundary defect, not yet minimized to a standalone
upstream program. It is distinct from the historical repeated-capture environment
pollution issue: the reproduction runs once in a fresh process under
`withoutModifyingEnv`.

## Workaround

No production workaround. The closure-flow compatibility report explicitly
excludes this one distinct root set before running either checker and preserves
the failing full-run log. The other 438 distinct captures and 69 fixtures are
compared unchanged; the excluded set is not claimed to pass.

## Upstream tracking

none

## Resolution and regression

Open; no capture, source, compiler-policy or validation requirement was changed.
