---
id: FIR-BUG-impure-none-result-dead-objects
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

A run could end normally with a result that reaches a released object, or store such
a value or a cycle of objects as a constant.

## Minimal reproduction

* `s := "abc"; f := pap pair [s]; dec s; return f`: the closure holds a released string.
* `x := N{erased}; x.0 := x`, returned under a closure or used as a constant.

## Exact commands

```sh
lake build Fir.LeanIR.Spec.Tests.DeadObjects
```

## Expected semantics

These runs go wrong. Lean's compiler produces none of them.

## Actual behavior

At 3989b801b all three runs ended normally. `observe` shows a closure by its name and
does not look at the captures. `persistAt` stops at an object that is already
marked, so it does not see a cycle.

## Proof or differential evidence

Evaluation of `Spec.step` before and after the change. The binaries were not run.

## Semantic impact

`checkModule` accepts these programs, and `checkTier1Wide` rejects them. The theorem
about accepted programs is not affected. A theorem without the ownership check would
have to promise something about released objects.

## Classification and triage

The C code would return such a value without reading the released object.

## Workaround

none

## Upstream tracking

none

## Resolution and regression

`deepLive` in `Fir/LeanIR/Spec/Step.lean`, asked where the entry returns and in
`cache`. Programs with exact ownership pass
(`Maintained.deepLive`).
