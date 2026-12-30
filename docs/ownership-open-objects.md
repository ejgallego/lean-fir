# Ownership check: open objects

`Accepted` needs `Spec.checkTier1Wide`. Statement B (`tableCorrect`) and the final goal both have `Accepted` as a premise.
The proof that the check is sound is in `Fir/LeanIR/Spec/Ownership*.lean`.

## Problem

Lean expands a reset and a reuse into a test `isShared x`, two joins and stores. Between the test and the stores the object
has open slots: its fields moved to locals. Lean puts branches, calls and further resets there. The first check had one rule
for each shape of this code. It rejected all 13 real applications in the sweep of 2026-12-30.

## Design

One invariant for a function body (`Body`, `OwnershipInvariant`) covers all these shapes.

1. **Roles.** A binding is `moved`, `loan n`, `own n`, `hollow js` or `flag b`. `hollow js` has the only share of an object
   whose slots `js` are open. `flag b` is the known answer of `isShared`. The open slots of a state are a function of the
   bindings: `holes`. No operand reads a `hollow` binding, so a body cannot reach an open object, its own or that of a
   frame below.
2. **Kept fields.** `Kept h F` says that the heap has the cells `F` with their fields. A callee gives the heap back with
   `Kept`. Only a store into an object changes the fields of a cell, and it needs an open object, which no frame below
   refers to. Stores of scalars keep the fields.
3. **Anchors.** A loan is justified without the heap: its location has an owner in the bindings, or it is a closed field
   of an anchored cell in `F`. With `Kept` and exact counts, an anchored cell is live.
4. **Facts.** The context has facts about names: `y` is field `j` of `x`, `y` has the value of `x`, `x` is a constructor on
   the heap, perhaps with a known number of fields. A loan ends when its last anchor is spent. Facts survive calls and jumps.
5. **Reset.** On the exclusive path of `isShared x`, `x` becomes `hollow js` for the fields that have a name, and these
   names become owners. `oproj j x` opens slot `j` when the code releases the field later, frees the object, or stores
   another value into the field.
   A store closes a slot. A slot also closes without a store when its fact still holds and the name owns a share: Lean
   omits the store of a field that did not change.
6. **Exclusive objects without an open slot.** `Excl` says that the next instruction starts with an exclusive object. When
   the code writes to the object only later, the check sets it aside: it opens the slot `maxObjectFields`. No constructor
   has this slot (`Openable`), so nothing leaves the object. The slot records that the object has one owner.
7. **Constants.** A constant is never freed, so its binding has spare shares. When a jump lends it to a join, the parameter
   becomes an owner with spare shares (`jumpConstant`).
8. **The panic report.** The machine answers `panicCore` itself. The call consumes the message and returns the default with
   a share of its own (`reports`).
9. **Branches.** With a known enumeration type, only the arms that a value of the type can reach are checked.

The check runs in the kernel. `decide +kernel` proves `Accepted` for small programs.

## Result

Rejected functions, with the captures of the sweep of 2026-12-30:

| Program | Functions | Before | Now |
| --- | ---: | ---: | ---: |
| con-leche | 4051 | not measured | 235 |
| lean-zip (4 programs) | 1144 | 149 | 22 |
| fir-selfhost-encode | 1013 | 168 | 17 |
| bv-bitblast | 328 | 103 | 3 |
| lean-json | 310 | 25 | 9 |
| prettyM | 44 | 5 | 2 |
| fir-selfhost-lower | 1503 | not measured | 35 |
| illuminate | 1056 | not measured | 9 |

Of the 725 corpus programs, 719 are accepted (691 before). Of the real applications, `lean-zip:deflateStored` is accepted.

## What is left

| Reason | Functions |
| --- | ---: |
| `del` of an object with an unknown number of fields | 327 |
| a loan into a join whose parent goes out of scope (all in con-leche) | 10 |
| an import without parameters | 1 |

A function that several programs share counts once for each.

### Decision needed: `del`

`del x` frees a cell and does not release its fields. This is right only if the code took every field out before. Lean
does that. The instruction does not say how many fields the object has, so the check cannot confirm it. When the function
built the object itself, the number is known and the check accepts the `del` (`delete`, `OwnershipStore`). In the 327
functions above it is not known. If there was one more field, the program would still be safe: the count of the lost
child would be too high, and it would never be freed.

Two ways to accept these functions:

* **Allow lost shares (recommended).** `ResultRel` says that counts are exact for the shares of the host and the result. It
  would say: exact for the shares of the host, the result, and a list of lost shares. The host can still call again.
  No new assumption about programs. The statement then does not exclude a memory leak in the source program.
  Changing `ResultRel` alone breaks `ResultRel.legalNext`, because the start of the next call also needs exact counts.
  So `Owned` carries the lost shares into the next call, as roots that nobody can reach. `ListRel`, `RelatedStart` and the
  shares of the host keep the visible roots. The blocks that are never freed count as used memory. This needs a proof of a
  second call that uses only visible roots. `HostedAgrees` and `BinaryPureBridge` also use the result relation.
* **Take the number from `cases`.** A run in which a value matches a constructor and has another number of fields would be
  invalid. This follows the decision about values that contradict Lean types. It covers about 70 % of the functions,
  because structures have no `cases`, and every application above has at least one of the others. So it does not make one
  more application accepted.

### Run time

The check of a body takes time linear in the number of bindings of constants. An earlier version tried two numbers of shares
for each constant, which did not end on `ConLeche.ofListCertStmts` (26 constants). For `fir-selfhost-compileBinary` the
measurement did not finish in 400 seconds. Most of that time seems to go to the list of reachable functions
(`reachClosures`), which compares lists of names. This is not measured in detail.
