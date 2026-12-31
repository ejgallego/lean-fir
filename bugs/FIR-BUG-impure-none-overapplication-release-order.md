---
id: FIR-BUG-impure-none-overapplication-release-order
status: confirmed
classification: fir-semantics
lean-toolchain: leanprover/lean4:v4.37.1
lean-revision: 6be762c4573d467cf3159beda61a8e74cc269a36
phase: impure
pass: none
discovered-by: independent-review
first-seen: 2026-12-31
reproduction: bugs/repro/OverapplicationReleaseOrder.lean
regression: none
---

# Summary

When a closure is applied to more arguments than it takes, Lean releases it after
the first call. FIR's machine releases it before that call. During the call,
`isShared` can therefore say "exclusive" where Lean's runtime says "shared".

## Minimal reproduction

A closure `f` captures `x`. The program applies `f f 1 1`, one argument too many.
The callee drops its `x`, applies its own `f`, and the second call tests `x`. The
Lean file runs this on `Spec.step`; `bugs/repro/overapplication-release-order.c`
is the same program on Lean's runtime.

## Exact commands

```sh
lake env lean bugs/repro/OverapplicationReleaseOrder.lean
leanc -o .deps/oversat bugs/repro/overapplication-release-order.c && .deps/oversat
```

## Expected semantics

`isShared x = 1`, as Lean's runtime prints. In `apply_oversat`
(`src/runtime/apply.cpp`, read at v4.37.0) the first call comes before
`lean_free_object(f)` and `lean_dec_ref(f)`. Exact and partial applications
release the closure first, and FIR agrees with Lean there.

## Actual behavior

`Spec.step` gives `isShared x = 0`: `applyClosure` releases `f` before it calls.
In the second application `f` then has count 1, so `x` is handed over with its
only share.

## Proof or differential evidence

Both programs were run on 2026-12-31 with Lean v4.37.1. `checkModule` accepts the
program.

## Semantic impact

The results differ only if they depend on `isShared`. The machine answers
"exclusive" where the runtime answers "shared". `ExclusivityPolicy.sound` allows a
policy to err only in the other direction, so no choice of policy covers this. No
Lean source program that reaches this state is known; `f f` has no Lean type, and
the reproduction is written in LCNF.

## Classification and triage

A difference in the source semantics. FIR's Wasm backend appears to have the same
order as FIR's machine: `closureMatches` consumes the closure and retains its
captures, and the row then makes the call (`applyCandidateAt` in
`Fir/Wasm/Lower.lean`). This was read in the code, not tested.

## Workaround

none

## Upstream tracking

none

## Resolution and regression

unresolved. A repair moves the release of the closure to the return of the first
call. That changes `Spec` and needs an approved proposal. The backend would have to
change in the same way.
