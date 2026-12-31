---
id: FIR-BUG-wasm-none-live-matcher-requirement
status: candidate
classification: wasm-adapter
lean-toolchain: leanprover/lean4:v4.37.0-rc2
lean-revision: 97c12b4b3a30da846df0acb6ea9bedffa21428ea
phase: wasm
pass: none
discovered-by: differential-test
first-seen: 2026-12-15
reproduction: docs/lcnf-semantics-spec.md
regression: none
---

# Summary

An existential candidate check and correct application arity do not imply
a matching branch for the closure in the caller's local.

## Minimal reproduction

Hand-build a program with two declarations, main followed by project.
Main captures the first tagged argument in project and applies that closure
to its second tagged argument. Project returns its first parameter. Change
only the unused second parameter of project from a tagged object to UInt64.
The caller still passes a tagged object. This intentionally breaks the
agreement between the caller and the eventual callee.

## Exact commands

With the Lake cache environment in AGENTS.md, run the diagnostic separately.

```sh
make talos-setup
make blueprint-targets
cd blueprint
lake env lean Tests/LiveMatcherProbe.lean
```

## Expected semantics

A proof that infers live matcher existence from `WasmSupported` and
successful checked compilation alone would have to cover this program.
For the source interpreter the second parameter is unused, so the first
tag, 11, is the result. The ordinary well-matched control returns that tag
in both interpreters.

## Actual behavior

Both programs satisfy `supportedProgram` and pass `checkUnifiedCompilation`.
Both fail the separate `checkUnifiedProgram` source fragment test. With
the mismatched parameter the source returns 11 at fuel eight. Ordinary and
filtered Wasm both trap at the unreachable instruction even at fuel 100.

## Proof or differential evidence

`supportedClosureCall` in `Fir/Wasm/WellFormed.lean` checks whether any
declaration and capture count could accept these argument kinds.
`closureApplicationSafe` checks the remaining arity. At count zero the
first parameter of project can accept a tagged argument. At the actual
count one a tagged argument is incompatible with UInt64. The guard for
project with arity two and one capture is absent. See
`exists_branch_mem_compileClosureCandidatesForTarget_iff` in
`FirBlueprint.Targets.PapPathGap`.

## Semantic impact

This rules out a proposed implication about these two predicates. There is
no evidence here that typed Lean emits this program or that it satisfies
the stronger concrete compiler correctness contract. The comparison of
dispatch paths deliberately covers the common miss. Changing candidate
selection cannot create the missing match.

## Classification and triage

Candidate proof premise gap at the Wasm boundary. To justify a guaranteed
hit, derive agreement with the actual declaration and parameter slice from
the source evidence available to the consumer. This diagnostic establishes
no requirement to accept an ill-kinded call or change validation.

## Workaround

None.

## Upstream tracking

None.

## Resolution and regression

Unresolved. Keep the synthetic probe separate from the supported execution
suite. A stronger checker could legitimately reject the example.

## Supplied void argument, 2026-12-19

In [`blueprint/Tests/ErasureProbe.lean`](https://github.com/ejgallego/lean-fir/blob/dcd05d809/blueprint/Tests/ErasureProbe.lean), the supplied case captures a box
and applies the closure to a box in a void slot. Project ignores that
argument. FIR returns sharing bit 0. Ordinary and filtered Wasm trap at
unreachable. Changing the supplied operand to literal erased gives 0 on
all three executions. Both pass supportedProgram and checked compilation
and fail checkUnifiedProgram. This is a supplied-argument mismatch, distinct
from canonicalization of a fixed argument during allocation.

The files linked at `dcd05d809` were removed from the tree. The links show them at
the last archived commit that had them.
