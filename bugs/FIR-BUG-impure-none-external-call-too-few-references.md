---
id: FIR-BUG-impure-none-external-call-too-few-references
status: fixed
classification: fir-semantics
lean-toolchain: leanprover/lean4:v4.37.1
lean-revision: 6be762c4573d467cf3159beda61a8e74cc269a36
phase: impure
pass: none
discovered-by: invariant-check
first-seen: 2026-12-31
reproduction: Fir/LeanIR/Spec/Tests/DeadObjects.lean
regression: Fir/LeanIR/Spec/Tests/DeadObjects.lean
---

# Summary

An external call could take over more references than there are. The source
ended in a defined failure, because the reference host refuses such a call.

## Minimal reproduction

`Nat.add x x` with both parameters owned, where `x` is a large number whose
count is 1. Both arguments are live when the call starts.

## Exact commands

```sh
lake build Fir.LeanIR.Spec.Tests.DeadObjects
```

## Expected semantics

The run goes wrong, like a second `dec` on a released object.

## Actual behavior

`Request.typed` and the check for live arguments were true. The host answered
`unsupported ownership`, which is a defined failure that the binary would have
to reproduce. `Nat.mul` and `Nat.decEq` behave the same. With count 2 the calls
succeed.

## Proof or differential evidence

Evaluation of the reference host on these requests. The binary was not run on
them.

## Semantic impact

A theorem without the ownership check would be false or would need an extra
premise. Programs that pass the ownership check never make such a call
(`CallState.argsLive`), so `TableCorrect` is not affected.

## Classification and triage

A comparison of each count with the number of owned arguments is not enough:
two arguments may share an object below the top.

## Workaround

none

## Upstream tracking

none

## Resolution and regression

`Request.argsPaid` in `Fir/LeanIR/Spec/Step.lean` releases the owned arguments
one after the other, and `Request.argsLive` includes it. Every lent argument must
then still be live. So a call that lends and gives away the only reference of one
object goes wrong too.
