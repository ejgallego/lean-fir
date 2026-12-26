---
id: FIR-BUG-impure-none-erased-value-applied
status: confirmed
classification: fir-semantics
lean-toolchain: leanprover/lean4:v4.37.1
lean-revision: 6be762c4573d467cf3159beda61a8e74cc269a36
phase: impure
pass: none
discovered-by: adversarial-review
first-seen: 2026-12-26
reproduction: bugs/repro/ErasedApplication.lean
regression: none
---

# Summary

Lean can apply a value that it has erased. The application returns that value.
The FIR source semantics treats it as undefined behavior, and the compiler
refuses the program.

## Minimal reproduction

```lean
@[noinline] def through {α : Sort u} {β : Sort v} (f : α → β) (g : β → Nat) (x : α) : Nat := g (f x)
def candidate (n : Nat) : Nat := through (fun (_ : Nat) => True.intro) (fun _ => 7) n
```

`Nat → True` is a proposition, so the caller passes an erased argument for `f`.
In `through` the result type is a `Sort` variable, so `f x` stays:

```
def candidate n : tobj := ... let _x.2 := through._redArg ◾ _f.1 n; return _x.2
def through._redArg f g x : tobj := let _x.1 := f x; let _x.2 := g _x.1; return _x.2
```

## Exact commands

From `.deps/talos-434/project`, after `make talos-check`:

```sh
lake env lean ../../../bugs/repro/ErasedApplication.lean
```

## Expected semantics

Lean returns 7. `lean_apply_n` in Lean's runtime starts with a test for a scalar
function value ("f is an erased proof"), releases the arguments and returns it.
This was read in a local Lean checkout, not at the pinned revision.

## Actual behavior

- Source: `applyClosure` asks for a heap location and throws `.invalid`, so the
  run ends in `goesWrong`.
- Compiler: `malformed "named-call argument is not Lean-compatible with its
  parameter ABI"`, for the erased argument at a `tobject` parameter.

## Proof or differential evidence

The reproduction runs both. A control with an ordinary function in the same
place terminates in the source, and its binary returns 7.

## Semantic impact

No wrong binary results from this program, since it is refused. The contract is
not violated: undefined source behavior permits anything. But Lean defines the
run, so the source semantics is too weak here. If the erased value reached an
application by a way that compiles, for example through a field, the emitted
matcher would trap on word 0. No such program has been found or excluded.

## Classification and triage

Source semantics (shared, root) and lowering of erased arguments. A rule
"applying a value without a location releases the arguments and returns it"
would follow Lean. The binary would then need a test before the first matcher
at each application, so every program with an application would change.

## Workaround

None.

## Upstream tracking

None.

## Resolution and regression

Open.
