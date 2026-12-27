---
id: FIR-BUG-wasm-none-format-closure-match-inventory
status: fixed
classification: validation-harness
lean-toolchain: leanprover/lean4:v4.37.1
lean-revision: 6be762c4573d467cf3159beda61a8e74cc269a36
phase: wasm
pass: none
discovered-by: artifact-regression
first-seen: 2026-12-27
reproduction: integration/talos/artifact/FirWasmSourceExample.lean
regression: integration/talos/artifact/check-resident-pretty-format.mjs
---

# Summary

Hard-coded Format inventories drifted from the lowered module. The
first mismatch prevented later resident checks from running.

## Minimal reproduction

Generate the `Std.Format.prettyM` resident checkpoints at `3bf19e439`.
The first mismatch occurs in `FirWasmSourceExample.lean` after linking
closure projections.

## Exact commands

With FIR's Lake cache and worktree-local temporary directory configured, run

```sh
FIR_PRETTYM_EXHAUSTIVE_CHECKPOINTS=1 bash integration/talos/artifact/check.sh
```

## Expected semantics

The match and partial-application steps must consume precisely the lowered
operations, retain the stable dispatch tables and export the corresponding
helper functions.

## Actual behavior

The test expected 118 matches and 133 partial applications. The lowered
module has 119 and 150 respectively. The new match is
`instInhabitedOfMonad` at arity 4 with no fixed arguments. A later check expected 13 descriptors
for the 11 selected styled targets. Their 68 partial applications require
17 distinct descriptors, including four extra erased prefixes.

## Proof or differential evidence

Both `getObjTagNat` signatures are unchanged. The 150 partial applications
require 41 distinct helper shapes. The focused Lean and engine checks agree
on the operation lists and helper exports.

## Semantic impact

This blocked validation of the fixture. The changed counts alone provide
no evidence of an incorrect runtime effect.

## Classification and triage

The tests duplicated facts about the fixture that are established by lowering.

## Workaround

None.

## Upstream tracking

Local.

## Resolution and regression

Compare the resident inventories with the lowered lists, retaining the
signature checks, independent export checks and import accounting. The styled
trace checks keep the same bounds on imports outside partial application.
Use the reviewed list of 11 styled targets to select partial applications
from the styled checkpoint before helper installation. Check that every
target occurs and that their first-occurrence descriptor list equals the
entire closed descriptor table in order.
