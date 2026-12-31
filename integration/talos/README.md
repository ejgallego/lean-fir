# Compiler proofs on Talos

This package proves that FIR's WebAssembly backend preserves the
[semantics of Final Impure LCNF](../../docs/lcnf-semantics.md). The Wasm
semantics comes from Talos. The package is separate from FIR's default build,
because Talos changes fast and is under the AGPL version 3.

From the repository root:

```sh
make talos-setup
make talos-check
```

The first command checks the pinned Talos revision, applies our patch and copies
this directory into `.deps/talos-434/project`. The second one repeats the setup,
builds all proofs and runs the axiom audit described below. See the
[workspace notes](../../tooling/talos-435/README.md).

## The statement

The goal is `CompilerV2Goal binaryModel callPrimitives`. `CompilerV2Goal` and
`Correct` are defined in [Contract.lean](../../Fir/Compiler/Contract.lean).
`binaryModel`, in [BinaryModel.lean](FirTalos/Binary/BinaryModel.lean), runs the
emitted bytes: it decodes them and executes the result with the semantics of
Talos.

The goal is not proved yet. [JointCorrect.lean](FirTalos/Binary/JointCorrect.lean)
has the current state:

- `tableCorrect`: the compiled bytes behave like the source, for every accepted
  program that satisfies `Gaps`.
- `Gaps`: the open conditions on a program. They say that it uses only runtime
  helpers that are proved.
- `goal_of_gaps`: the goal follows if no accepted program has a gap and the
  compiler accepts every supported program.

The [Blueprint](../../blueprint/README.md) tracks what is proved and what is
open. This file does not repeat it.

## Reading order

The [proof strategy](../../docs/proof-strategy.md) explains the argument in one
page. Its parts are in these files under [FirTalos](FirTalos/):

| Part | Start with |
| --- | --- |
| From FIR's symbolic Wasm to Talos syntax | [Adapter.lean](FirTalos/Adapter.lean) |
| General simulation, with ideal runtime operations | `compiled_meetsContract_hosted` in [HostedSimpleGround.lean](FirTalos/HostedSimpleGround.lean) |
| Tail calls | [TailCallRefinement.lean](FirTalos/TailCallRefinement.lean) |
| Export routing | [ExportRoutingRefinement.lean](FirTalos/ExportRoutingRefinement.lean) |
| Linking of the runtime helpers | [Linking.lean](FirTalos/Binary/Linking.lean) |
| The table of proved helpers | `All.entry` in [JointAll.lean](FirTalos/Binary/JointAll.lean) |
| One theorem for all programs the table covers | `tableContract` in [JointTheorem.lean](FirTalos/Binary/JointTheorem.lean) |
| From the bytes to the goal | [JointCorrect.lean](FirTalos/Binary/JointCorrect.lean) |

## Axioms

[TrustInventory.lean](FirTalos/TrustInventory.lean) lists the axioms of selected
theorems, and [TrustAudit.lean](FirTalos/TrustAudit.lean) fails the build if a
list changes. These are theorems of the earlier proof. The audit does not cover
`tableCorrect` and `goal_of_gaps` yet. Check them with `#print axioms`: they
should use only `propext`, `Classical.choice` and `Quot.sound`.

## Tests on real runs

- `FirTalos.runDifferential`, in [Differential.lean](FirTalos/Differential.lean),
  runs a program in FIR's older interpreter and in Talos, and compares the
  results.
- [artifact](artifact/README.md) emits Wasm files and runs them in Node and in
  browsers.
- [retained-initializer](retained-initializer/README.md) checks proofs about an
  initializer taken from lean-zip. Run it with `make retained-initializer-check`.

## The earlier proof

An earlier proof starts from the older interpreter. Its main theorem is
`ConcreteSupportedExport.terminatesWith_of_rootedExecEvaluates` in
[ConcreteRootedTerminal.lean](FirTalos/ConcreteRootedTerminal.lean). It covers
runs that return, under extra conditions, and says nothing about the emitted
bytes. The axiom audit and the lean-zip check still use it.

Many of the `Concrete*` files serve only this proof. The current proof builds on
the others, such as the helper proofs in `ConcreteResident*`, and on most of
`FirTalos/Correctness/`.

The `W6-*.md` documents describe the earlier proof as it was when they were
written. The artifact checks still read [W6-COVERAGE.md](W6-COVERAGE.md).
