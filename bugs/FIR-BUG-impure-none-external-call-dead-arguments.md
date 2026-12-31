---
id: FIR-BUG-impure-none-external-call-dead-arguments
status: fixed
classification: fir-semantics
lean-toolchain: leanprover/lean4:v4.37.1
lean-revision: 6be762c4573d467cf3159beda61a8e74cc269a36
phase: impure
pass: none
discovered-by: differential-test
first-seen: 2026-12-30
reproduction: Fir/LeanIR/Spec/Tests/DeadObjects.lean
regression: Fir/LeanIR/Spec/Tests/DeadObjects.lean
---

# Summary

An external call was answered or refused by the host although its arguments
reach a released object or a cycle of objects. The emitted helper can return
where the source fails.

## Minimal reproduction

An array holds `c`, and the only field of `c` is the array. `Array.pop` on it
releases `c`, and through `c` the array that it returns. A second example is
`s := "abc"; dec s; String.decEq s t`.

## Exact commands

```sh
lake build Fir.LeanIR.Spec.Tests.DeadObjects
```

## Expected semantics

The run goes wrong before the host is asked. Lean's compiler makes no such
call, so nothing is promised about it.

## Actual behavior

The host refused `Array.pop`, a defined failure, and the binary returned 42.

## Proof or differential evidence

The differential test compared 1,869 runs of source and binary at 173cd3638
and found this one difference. With exact ownership the arguments are always
live (`CallState.argsLive`), so the present theorem does not see it.

## Semantic impact

Correctness without an ownership condition is false for such programs.
Theorems for accepted programs are not affected.

## Classification and triage

The check is stricter than the C runtime, which could for example return an
array with a released element untouched. 2,761 runs of 734 corpus programs
have the same outcome before and after (measured on `phase2/live-arguments`).

## Workaround

none

## Upstream tracking

none

## Resolution and regression

`Request.argsLive` in `Fir/LeanIR/Spec/Step.lean`, asked by `external`.
