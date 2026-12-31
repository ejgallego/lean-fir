# Proof strategy

One page. If a piece of work does not reduce a count below, it needs a stated
reason. The statement is `CompilerV2Goal` in `Fir/Compiler/Contract.lean`.

## The argument

```
Final Impure LCNF
   | 1. general simulation      one theorem, one case per instruction
Wasm with ideal runtime operations, before the tail-call pass
   | 2. module passes           tail calls, export routing (Wasm to Wasm)
Wasm with ideal runtime operations, as compiled        = Tier 1
   | 2. module passes           names, decrements (inside the linker)
   | 3. linking                 one theorem, one premise per runtime operation
Linked Wasm with emitted helpers
   | 4. encoding                decoding the bytes gives the linked module
.wasm bytes                                            = Tier 3
```

1. **General simulation.** Any accepted program, any function body, any call
   stack. The cases are the constructors of `Code` and `LetValue`, and the
   return into each kind of frame.
2. **Module passes.** No source program appears. The tail-call pass turns a
   function body into a loop, so the simulation cannot describe its output.
   The linker starts with two more passes of this kind. `BinaryNames.prepare`
   renames functions. `specializeCheckedDecrementInstructions` drops a checked
   decrement of a local of kind `tagged` (an earlier wider version also
   specialized `object`, where an accepted program broke the invariant:
   `bugs/FIR-BUG-wasm-none-untied-join-decrement.md`). The choice depends on the
   call site, so it cannot be a premise about one operation. Proving the
   current pass semantically from "a local of kind `tagged` holds an immediate"
   replaces the temporary syntactic identity premise `WarmUnchanged`.
3. **Linking.** If every emitted helper refines its ideal operation, then the
   linked module refines the module with ideal operations. A helper proof is a
   premise of this theorem and mentions no program. The code of an operation
   depends on the calling function, since it can use scratch locals behind the
   locals of that function. The theorem is `Linking.Linked.runs`. Open: a call
   finds its arguments on the stack (`Supplied`, from validation), the output of `ResidentLinker` satisfies `Linked`,
   the hosted model satisfies `Ideal.Laws` and `Agrees`, and the operations.
4. **Encoding.** Done for closed modules (`BinaryModel.binary_transport_step`).

## The counts

| Part | Count | Zero means |
| --- | --- | --- |
| 1 | Open fields of `OpenStepObligations` | Every instruction is proved |
| 1 | Hypotheses of the general theorem that `Correct` does not give | It proves `Correct` |
| 2 | Passes without a refinement theorem | Parts 1 and 3 fit together |
| 3 | Runtime operations without a helper proof | Every helper is proved |
| 3 | Hypotheses of the linking theorem other than helper proofs | It proves Tier 3 |

Coverage (`Covers`: the compiler accepts every supported program) is counted
apart.

### Single source of truth

The Verso Blueprint
([Overview](../blueprint/FirBlueprint/Chapters/Overview.lean) and tagged open
nodes in [UnifiedFrontier](../blueprint/FirBlueprint/Chapters/UnifiedFrontier.lean))
is the single prose tracker for these five counts (plus `Covers`). Until Verso
Blueprint computes open conditions directly from Lean
([blueprint-requirements.md](blueprint-requirements.md)),
**`FirTalos.Linking.Joint.Gaps` (`integration/talos/FirTalos/Binary/JointCorrect.lean`)
is the reference for linking conditions** rather than
`python3 scripts/proof_swarm.py counts`, and **every commit that changes `Gaps`
or `All.entry` updates its Blueprint entry in the same landing**. Do not
maintain duplicate manual scorecards in markdown; if the Blueprint lacks a view
needed to track these counts, fix the Blueprint itself.

## Rules

- No new theorem for one family of programs, unless the reason is written in
  the assignment. A concrete program is a test of a general theorem.
- A premise that some accepted program violates is a defect of the theorem, not
  an open case. Repair the statement first.
- **Minimal TCB boundary:** Keep emitter bytecode, helper recognition,
  per-helper reserve formulas, and allocator internals inside the proof; the
  top-level statement speaks only of source semantics, Wasm execution,
  observations, and (at most) a small lowering-independent source bound.
- **Fix bugs at the source, not in the statement:** Never add a theorem
  exception or carve-out for a runtime or emitter bug; file a `bugs/` card and
  fix the implementation.
- **Single-RFC contract changes:** Any change to `CompilerV2Goal`, `Correct`,
  or `Spec` requires one maintainer-approved RFC via the coordinator before
  implementation, kept separate from coverage-landing work.
- `Joint.Check.tableContract?` is a diagnostic and regression probe, never a
  shipping substitute for discharging `tableContract`'s premises universally.
- Test each interface early with one small program that goes through all layers.
  The first one allocates, calls a helper and releases its memory.

## What stays trusted

Lean up to Final Impure LCNF, the Wasm semantics and decoder of Talos, the Wasm
engine, and the host functions that a program imports.
