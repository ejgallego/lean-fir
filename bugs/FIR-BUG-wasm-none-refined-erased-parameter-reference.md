---
id: FIR-BUG-wasm-none-refined-erased-parameter-reference
status: confirmed
classification: wasm-adapter
lean-toolchain: leanprover/lean4:v4.37.1
lean-revision: 6be762c4573d467cf3159beda61a8e74cc269a36
phase: impure
pass: none
discovered-by: adversarial-review
first-seen: 2026-12-26
reproduction: bugs/repro/RefinedErasedParameter.lean
regression: none
---

# Summary

`erasedOnlyParameter` gives a parameter that Lean declares as `tobject` or
`tagged` the erased lane when the body only forwards it to erased parameters.
The source semantics still binds the argument itself. If the argument is a
reference, the source value and the word 0 of the binary are not related.

## Minimal reproduction

`bridge x y` releases `y` and passes `x` to a function whose parameter is erased.
`entry p` captures `p` in a partial application of `bridge` and releases it. The
fixture shows which checks accept this program. `stored` and `applyStored` add an
application site and are accepted by `checkTier1Wide`.

## Exact commands

With the build's `LEAN_PATH`:

```sh
lean bugs/repro/RefinedErasedParameter.lean
```

The row that passes 0 is made by `applyArgument` in `Fir/Wasm/Lower.lean`.

## Expected semantics

An application binds the reference in the new closure. Dropping that closure
without a call releases the reference.

## Actual behavior

The row of `apply_n` passes 0 at the parameter. If the closure is only partially
applied, the new closure holds 0. If it is dropped without a call, the binary
keeps the object. Before the apply functions the application had no row and trapped.

## Proof or differential evidence

The relation between closure captures (`Captures.slot`) does not hold in the
state after the partial application, so the general proof needs an answer.

`checkTier1Wide` rejects `bridge`, and so do the stricter checks: an object
local at an erased parameter fails with `call arguments`. Only `checkTier1Erased`
accepts it.

`checkTier1Wide` accepts a variant (`stored` in the fixture). The certificate
checks the body of a join point where a jump enters it. The classification also
reads the body of a join point that is never entered. If the only forwarding call
stands there, the parameter is refined and the program is accepted. With a direct
call (`second`), `checkTier1Ownership` accepts it as well.

The emitted binary of `applyStored` leaks one object per call. The entry was changed
to allocate `q` itself, a constructor with one field, and called in node. After the
first call `fir_heap_frontier` grows by 40 bytes in each call, and after 200000 calls
the memory has grown from 2 to 124 pages. If `stored` does not mention `x`, the
parameter is not refined. Then the frontier stays and the memory keeps its 2 pages.

## Semantic impact

The result is right: the body never inspects the parameter, and forwarding a
reference to a parameter that Lean declares erased is undefined in the source.
The binary can use more memory than the source.

## Classification and triage

`wasm-adapter`: the lane is chosen by the lowering, not by Lean.

## Workaround

None is needed for programs known today.

## Upstream tracking

None; the defect is in FIR.

## Resolution and regression

Open. The leak is a defect of the lowering and has no repair yet.

As an interim limit, the contract excludes these programs. `Accepted` also needs `Unrefined.unrefined`: no
function in the list of the certificates with closures has a refined parameter. The
list of `RC.reach` would not be enough, because it leaves out closure targets, and
`stored` is one. `unrefined` rejects both variants of the fixture. In the samples of
105 library functions, at both captures, and of 45 corpus programs, no accepted
program is lost. The compiler still accepts these programs, and the binary leaks.

`checkTier1Erased` needs a change of the lowering: remove the classification, and
pass the word 0 where argument and parameter disagree on being erased. The word 0 is
already a valid object word for an erased value. The change reaches about 30 files.
It does not remove the side conditions of `GeneralCoverage`, which have other causes.
