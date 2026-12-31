# Semantics of Final Impure LCNF

Final Impure LCNF is the program after the `saveImpure` pass: what `EmitC`
receives. FIR defines its meaning in [Fir/LeanIR/Spec](../Fir/LeanIR/Spec.lean).
The same definitions could serve as the target of a proof for `Lean → LCNF` and as
the source of a proof for a backend. FIR does the second for Wasm32.

This page is a guide to the Lean files, which are the definition. Lean version:
v4.37.1.

## The machine

`step` is a total, deterministic function on states ([Step.lean](../Fir/LeanIR/Spec/Step.lean)).
The table at the top of that file maps each instruction to the lines of `EmitC.lean`.

| Part of the state | Contents |
| --- | --- |
| Control | initialize, call, apply, run code, or return |
| Frames | the call stack: suspended `let`s, excess arguments, constants being evaluated |
| Heap | an array of cells with object, reference count and flags |
| Globals | the constants evaluated so far |
| World, trace | a token for the outside world, and the external calls so far |

Choices to know about:

- **Word size is a parameter.** `UInt32` is boxed on 32 bits and immediate on
  64 bits. Small `Nat` limits and `USize` follow the word size as well.
- **Freed cells stay in the heap, marked dead.** The machine detects a dangling
  reference when it is dereferenced, passed to the host or returned from the
  program. Copying or storing one is not detected.
- **Scalar fields are bytes.** A byte is undefined until it is written.
- **Counts freeze on overflow**, as in `lean.h`.
- **`isShared` asks a policy.** The policy may call an exclusive object shared,
  never the opposite.
- **The host is a function** from request, heap and world to a reply. The machine
  runs `panicCore` itself: it reports the message and continues. The host can
  also report a panic with its reply, as array reads out of bounds do, or abort.
- **Primitives have types.** A call to a listed primitive with arguments that
  Lean's types exclude goes wrong.
- **No fuel.** A run ends, diverges silently, or reacts forever. Each start has
  exactly one behavior (`executes_unique`).

Undefined behavior has one form, `goesWrong`. It covers C's undefined behavior
and all conditions of the machine that C does not check. A reply that breaks the
host's rules, such as a value of the wrong type, also counts as `goesWrong`.

## Where to start reading

| File | Contents |
| --- | --- |
| [Arch.lean](../Fir/LeanIR/Arch.lean) | word size, which scalars are immediate, `ImpureType` |
| [Model.lean](../Fir/LeanIR/Spec/Model.lean) | `Value`, `HeapObject`, `HeapCell`, `Frame`, `Control`, `State` |
| [PrimitiveTypes.lean](../Fir/LeanIR/Spec/PrimitiveTypes.lean) | which arguments a primitive accepts |
| [Step.lean](../Fir/LeanIR/Spec/Step.lean) | `runCode`, `applyClosure`, `invoke`, `step` |
| [Execution.lean](../Fir/LeanIR/Spec/Execution.lean) | finite and infinite runs, and lemmas about them |
| [Behavior.lean](../Fir/LeanIR/Spec/Behavior.lean) | the public behavior of a run |
| [Target.lean](../Fir/Compiler/Target.lean) | `Behavior`, the outcomes of a run, shared with the Wasm side |
| [Check.lean](../Fir/LeanIR/Spec/Check.lean) | the structural check of a program |
| [HeapWF.lean](../Fir/LeanIR/Spec/HeapWF.lean) | the ownership invariant and what the theorems assume about the host |

The first four files define the language. The others are about it. The proofs are
in the subfolders `Ownership` and `Proofs`, and the tests in `Tests`.

## An example

`swap` exchanges the components of a pair. This is Lean's output, with the types of
the variables left out:

```lean
def swap p : obj :=
  let fst.1 := oproj[0] p;
  let snd.2 := oproj[1] p;
  jp resetjp.3 _x.4 isShared.5 : obj :=
    jp reusejp.6 _x.7 : obj :=
      return _x.7;
    cases isShared.5 : obj
    | Bool.false =>
      oset _x.4 [1] := fst.1;
      oset _x.4 [0] := snd.2;
      goto reusejp.6 _x.4
    | Bool.true =>
      let reuseFailAlloc.8 := ctor_0[Prod.mk] snd.2 fst.1;
      goto reusejp.6 reuseFailAlloc.8;
  let isSharedCheck.9 := isShared p;
  cases isSharedCheck.9 : obj
  | Bool.false =>
    goto resetjp.3 p isSharedCheck.9
  | Bool.true =>
    inc snd.2;
    inc fst.1;
    dec p;
    goto resetjp.3 ◾ isSharedCheck.9
```

The argument is cell 0, the pair `(3, 5)`. These are the heaps that `step` produces:

| Count of cell 0 | Path | Heap at the end | Result |
| --- | --- | --- | --- |
| 1 | `isShared` gives 0; two `oset` in place | cell 0 = `(5, 3)`, count 1 | cell 0 |
| 2 | `isShared` gives 1; `dec p`, then a new pair | cell 0 = `(3, 5)`, count 1; cell 1 = `(5, 3)`, count 1 | cell 1 |

Between the two `oset`, cell 0 is `(3, 3)`: the field that held 5 has moved to
`snd.2`. The ownership proof calls this an *open slot*. On the second path the join
point receives an erased value, since there is nothing to reuse.

## What is proved

| Theorem | Programs | Statement |
| --- | --- | --- |
| `executes_unique` | all | exactly one behavior |
| `checked_executes` | pass `checkOwnership` | the run never goes wrong |
| `wide_preservation` | pass `checkTier1Wide` | counts match ownership at every step; the run can go wrong only at a `ShapeGuard` |

The last two hold for every policy and every admissible host. They assume that the
arguments of the call are well owned. They use only the three standard axioms.

A `ShapeGuard` is `unreach`, a missing case, or a value whose representation
contradicts its Lean type. LCNF no longer has the types to exclude these, so this
is what a proof of `Lean → LCNF` would have to supply.

## What is tested

[SpecCorpus.lean](../Fir/Validation/SpecCorpus.lean) compiles 725 Lean programs,
runs them with `step` at 64 bits and compares the results with native values. All
agree. As a control, the check exchanges the arms of two-way `cases`; at least 80
programs must then give a different result. The programs are small. Lean expands
`reset` and `reuse` before this phase, so the machine runs their expansion.

Building that file also counts the programs that each check accepts, and fails if
a count changes:

| Check, at 64 bits | Accepted, of 725 |
| --- | ---: |
| `checkModule` | 725 |
| `checkOwnership` | 448 |
| `checkTier1Wide` | 643 |

Of the 82 programs that `checkTier1Wide` rejects, 47 have an initialization order.
In a separate analysis on 2026-12-30, 30 of the others had unsupported call
arguments, and 5 freed an object of unknown size. A sweep of 13 real applications
on the same day found that **it accepts none of them**, mainly because of code
between the test and the reuse of an object.

## Known limits

1. **An erased function that is applied.** `lean_apply` returns it unchanged; the
   machine goes wrong. A Lean program can do this
   ([card](../bugs/FIR-BUG-impure-none-erased-value-applied.md)).
2. **Initialization is defined but not proved.** The two safety checks reject a
   program that has an initialization order.
3. **Declaration classes come from outside.** The compiler driver does not compute
   from Lean's environment which constants are eager. `SpecLcnf.moduleOf` does,
   for the corpus. A constant wrongly treated as lazy hides a panic at startup.
4. **`isShared` is visible.** A program that returns the flag gives different
   results under different policies. No theorem says that the code Lean generates
   for reuse does not depend on the policy. The corpus shows no difference.
5. **`unreach` and a missing case arm** go wrong. In C they abort, or take the last
   arm. Only an unsound proof leads there.
6. **Writes to references are not covered by the safety theorems.** They assume a
   host that never changes an object it was lent (`ExternalOracle.Admissible`).
   `ST.Ref` and `IO.Ref` writes do, so the theorems do not apply to a program that
   uses them. The machine itself can run it.
7. **A closure applied to too many arguments** is released before the first call.
   Lean releases it after that call, so `isShared` can answer differently in
   between ([card](../bugs/FIR-BUG-impure-none-overapplication-release-order.md)).
8. **`String.decodeChar` at a position where no character starts.** Lean's types
   exclude this call. The machine asks the host, and should go wrong
   ([card](../bugs/FIR-BUG-impure-none-string-decodechar-spec-typed.md)).
9. **An erased result of a projection or a closure call.** The structural check
   accepts it and the machine gives the erased value, but the compiled code
   returns the original word or traps. No program of the corpus does this
   ([projection](../bugs/FIR-BUG-contract-erased-object-projection.md),
   [closure](../bugs/FIR-BUG-contract-erased-closure-result.md)).
10. **Not modeled:** threads and tasks, calls from the host back into Lean,
    exhaustion of memory or stack, and the wrapper around `main`.

## Questions for the Lean developers

1. Could one definition of this language serve both proofs, and who would own it?
2. Which component guarantees that representations match Lean's types? This is the
   missing premise of `wide_preservation`.
3. Is `dec` with `n = 1` an invariant? `CoalesceRC` can add up decrements, and
   `emitDec` asserts `n == 1`.
4. Can Lean's own proof hold for every exclusivity policy? Then it needs no
   assumption about overflow or about objects shared between threads.
5. `ExpandResetReuse` drops a store of an unchanged scalar field without comparing
   the types. Where is it guaranteed that they agree?
