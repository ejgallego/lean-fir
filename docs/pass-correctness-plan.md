# Compiler verification boundaries

The goal is to relate executions of Lean programs to the Wasm produced by
the compiler. Each step below needs a theorem about the actual transformation
and a way to supply its premises from the previous step. The
[Blueprint](../blueprint/README.md) records proved results, open claims and
counterexamples for the final impure LCNF boundary.

## Before final LCNF

[CheckedProgram](../Fir/LeanIR/Phase.lean) pairs a program with the
well-formedness evidence for its phase. Base and mono share Lean's pure
syntax but differ in whether polymorphism is allowed. Impure LCNF makes
representation, effects and ownership explicit.

For each pass, identify the admitted entries and relate observations
before and after the transformation. A simulation can take different
numbers of steps. The [impure observation relation](../Fir/LeanIR/PassCorrectness.lean)
compares the outcome, world, ordered events and reachable heap up to
address renaming. Unreachable garbage may differ.

The proofs of single passes were removed from the tree. Two of them, at the
last commit that had them, show what remains to compose.

- [Dead-variable elimination](https://github.com/ejgallego/lean-fir/blob/dcd05d809/Fir/LeanIR/Passes/ElimDeadProgram.lean)
  relates shadow programs under machine laws and an initial invariant.
- [Case simplification](https://github.com/ejgallego/lean-fir/blob/dcd05d809/Fir/LeanIR/Passes/SimpCaseCompilerBridge.lean)
  requires a sound case boundary and a successful shadow traversal.
  Comparing that traversal against a compiler run checks one input.
  General preservation also needs a correspondence proof for the pass.

Composition requires the output invariants of each pass to entail the
next pass's input conditions. Relating original source terms to captured
LCNF is a separate obligation.

## From final LCNF to Wasm

State the entry domain, external behavior and resource bounds for the
invocation. For a returning source execution, require the target to
return a related result and preserve the caller's stack. Event-prefix
agreement alone cannot establish a terminal result. Semantic faults and
continuing executions need their own observation claims.

[Named closures](https://github.com/ejgallego/lean-fir/blob/10275d471/docs/fir-ii-source-typing.md#what-crosses-a-named-call)
illustrate why these domains matter. A receiver can satisfy the local
argument check with evidence from its caller. A theorem for every export
must also justify other ways of entering that receiver.

For a self-contained binary, connect the validated module to emitted
bytes and discharge the assumptions on imports with their linked
implementations. [Artifact execution](wasm-artifact-generation.md)
provides independent regression tests of this boundary.
