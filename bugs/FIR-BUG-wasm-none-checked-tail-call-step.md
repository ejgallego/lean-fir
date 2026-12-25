---
id: FIR-BUG-wasm-none-checked-tail-call-step
status: fixed
classification: fir-semantics
lean-toolchain: leanprover/lean4:v4.37.1
lean-revision: 78f3e2cfc3289d521a7a045739d9f4d0eea95dca
phase: wasm
pass: none
discovered-by: refinement-proof
first-seen: 2026-12-25
reproduction: bugs/repro/CheckedTailCallStep.lean
regression: bugs/repro/CheckedTailCallStep.lean
---

# Summary

`linkModule` refused a module when the policy asks for a check after each step and for
the strict tail-call step. Without the check it linked the same module.

## Minimal reproduction

`f x := f x` with the only step `directSelfTailCallsRequired`.

## Exact commands

From the repository root, after `lake build Fir`:

```sh
lake env lean bugs/repro/CheckedTailCallStep.lean
```

## Expected semantics

`validateEachStep` adds checks. It does not change which modules link.

## Actual behavior

With the check: `resident linker found no direct self-tail calls`.

## Proof or differential evidence

Commit `626ca8113` made `sourceTailCalls` remove the self tail calls of the program before
the steps. `applyStepsPlanned` followed this, but the path with checks still ran the strict
step on the program, where no such call was left. Found in review of that commit.

## Semantic impact

None on compiled programs. `compileBinaryArtifact` does not use the checks.

## Classification and triage

A defect of the linker's diagnostic mode, on a branch that has not landed.

## Workaround

Leave `validateEachStep` off.

## Upstream tracking

None.

## Resolution and regression

The path with checks is now `applyStepsChecked`. Like the other path, its late step only
changes the helpers, and it validates the module after each step. The strict step still
needs a self tail call in the program. The reproduction and the guards at the end of
`Fir/Wasm/Emit/ResidentLinker.lean` run both policies in both modes.
