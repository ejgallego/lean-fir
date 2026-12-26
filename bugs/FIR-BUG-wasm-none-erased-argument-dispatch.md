---
id: FIR-BUG-wasm-none-erased-argument-dispatch
status: fixed
classification: wasm-adapter
lean-toolchain: leanprover/lean4:v4.37.1
lean-revision: 6be762c4573d467cf3159beda61a8e74cc269a36
phase: impure
pass: none
discovered-by: adversarial-review
first-seen: 2026-12-26
reproduction: bugs/repro/ErasedArgumentDispatch.lean
regression: bugs/repro/ErasedArgumentDispatch.lean
---

# Summary

A closure application whose argument and parameter disagree on being erased has
no row in the dispatch chain. The program compiled, Lean and the source
semantics return a value, and the binary reached `unreachable`.

## Minimal reproduction

```lean
@[noinline] def sink {β : Sort u} (n : Nat) (x : β) (g : β → Nat) : Nat := n + g x
@[noinline] def poly {β : Sort u} (n : Nat) (g : β → Nat) (x : β) : Nat := sink n x g
@[noinline] def callP (h : True → Nat) : Nat := h True.intro
def candP (n : Nat) : Nat := callP (poly n (fun _ => 7))
```

The relevant final code is

```
def callP h : tobj := let _x.1 := h ◾; return _x.1
def candP n : tobj := ... let _x.2 := pap poly._boxed ◾ n _f.1; let _x.3 := callP _x.2; return _x.3
```

The parameter `x` of `poly._boxed` has type `tobj`.

## Exact commands

From `.deps/talos-434/project`, after `make talos-check`:

```sh
lake env lean ../../../bugs/repro/ErasedArgumentDispatch.lean
```

## Expected semantics

`candP 3` is 10 in Lean. The source semantics returns too: `checkedValue`
accepts an erased value at an object parameter.

## Actual behavior

Before the repair, the compiler reported no error and the binary trapped. A control that passes a
number in place of the proof returns 10.

`compileClosureCandidateAt` emits a row only if `kindsLeanCompatible` holds for
the static kinds of the arguments and the parameters of the candidate.
`erased.leanCompatible tobject` is false, so the row for `poly._boxed` is
omitted. The same happens the other way round, with an object argument at an
erased parameter. That direction was seen only in a hand-written module.

## Proof or differential evidence

Hand-written modules with both mismatches pass `checkModule`. They also pass
`checkTier1Closures`, the ownership check with closures. Each builds the closure
and applies it in its entry function. So the statement that a
closure application follows the source for every program accepted by that check
is false until this is repaired or excluded.

## Semantic impact

A wrong binary without a compile error. The programs covered by the present
contract are not affected, because `checkTier1Ownership` rejects closures.

## Classification and triage

Lowering (shared, root). At a named call the same mismatch is a compile error.
Two repairs are possible:

- Convert at the row: pass a canonical immediate for an erased argument at an
  object parameter, and an erased word for an object argument at an erased
  parameter. The immediate must be safe to retain and release in the callee.
- Refuse the program. This needs the possible targets of an application, so
  it would also refuse programs that never meet the mismatch.

## Workaround

none

## Upstream tracking

none

## Resolution and regression

Fixed by the apply functions, which use the first repair. When no row of a site
matches, the site calls `apply_n` with object words, 0 for an erased argument. A row
of `apply_n` passes an erased word at an erased parameter. The reproduction expects 10
from the binary. A site whose own result is erased is not covered.
