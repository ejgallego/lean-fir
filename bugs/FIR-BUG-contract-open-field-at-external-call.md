---
id: FIR-BUG-contract-open-field-at-external-call
status: fixed
classification: fir-semantics
lean-toolchain: leanprover/lean4:v4.37.1
lean-revision: 78f3e2cfc3289d521a7a045739d9f4d0eea95dca
phase: wasm
pass: none
discovered-by: refinement-proof
first-seen: 2026-12-25
reproduction: bugs/repro/OpenFieldAtExternalCall.lean
regression: bugs/repro/OpenFieldAtExternalCall.lean
---

# Summary

The hosted model asks an external function to behave well only when the address
map names live objects and nothing else. An accepted program can call out while
a live object still points to a released one. No such map exists for that heap,
so the theorem has no assumption about the reply.

## Minimal reproduction

`both p = (g (f p.1), p.2)`, with two external functions on strings. Lean
updates the pair in place and writes the new component after both calls.

## Exact commands

```sh
lake build Fir
lake env lean bugs/repro/OpenFieldAtExternalCall.lean
```

## Expected semantics

The law for external functions covers every call that an accepted program makes.

## Actual behavior

The Tier 1 checker accepts `both`. `f` uses up the first component. At the call
of `g` the pair is live and its first field points to the released string.
`OracleRel` and `Frugal` say nothing about this call.

## Proof or differential evidence

`no_live_map` proves that no memory state and no map satisfy
`LiveMappedHeapRel` when a live constructor points to a released object. The
reproduction prints the heap at each call. Not proved in Lean: the negation of
`Contract.Correct`. The argument for it is a host that refuses such calls. It
satisfies the law, and the compiled program then stops where the source returns.

## Semantic impact

`Contract.Correct` for the hosted model cannot be proved for such programs.
The general theorem shows this as the premise `callOwnership`, which asks that
no object has an open field at an external call. The compiled code is right.
The source checker already proves the fact that a repair needs: no object
reachable from the arguments has an open field.

## Classification and triage

A defect of FIR's statement. `LiveMappedHeapRel` was introduced for
`FIR-BUG-contract-oracle-rel-dead-alias-string-deceq`: without it the law covers
requests with released arguments, which no target function can answer. The
condition belongs to the arguments of the request, and not to the whole heap.

## Workaround

The general theorem carries the premise `callOwnership`.

## Upstream tracking

None. Lean is not involved.

## Resolution and regression

Fixed in the contract, with the maintainer's approval (2026-12-25).
`OracleRel` and `Frugal` cover the requests whose reachable objects are all live
(`LiveArgs`). The hosted model uses `HeapRel` itself, without the condition on
released objects. `Ownership.liveArgs` proves `LiveArgs` for every checked call,
also when other objects have open fields.

The binary model kept the old condition. See
`FIR-BUG-wasm-none-binary-open-field-at-external-call`.
