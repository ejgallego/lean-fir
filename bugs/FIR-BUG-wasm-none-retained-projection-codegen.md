---
id: FIR-BUG-wasm-none-retained-projection-codegen
status: confirmed
classification: compiler
lean-toolchain: leanprover/lean4:v4.34.0-rc2
lean-revision: 6a10ac8c22beadecabdbb0919c2b50214762f91d
phase: wasm
pass: none
discovered-by: proof
first-seen: 2026-09-27
reproduction: https://github.com/ejgallego/lean-fir/blob/2ff995da0/integration/talos/retained-initializer/RetainedArrayCalls.lean
regression: none
---

# Summary

Lean's native compilation of pattern projections from the retained initializer
reported an unknown join point; the proof-only projections kernel-check.

## Minimal reproduction

The `capacityId`, `mkEmptySite` and `mkEmptyContinuation` definitions in
`RetainedArrayCalls.lean`, compiled as ordinary definitions rather than in its
`noncomputable section`. Each pattern-matches on `RetainedRC2.initializer.value`.
The following single projection also fails in a fresh batch process:

```lean
import RetainedDeclarations

def projectedCapacityId : Lean.FVarId :=
  match RetainedRC2.initializer.value with
  | .code (.let _ (.let capacity _)) => capacity.fvarId
  | _ => default
```

On 2026-12-12 the same failure reproduced independently of the retained
initializer on the FIR Blueprint capture of recursive length. The following
probe needs only its first parameter. The pinned compiler was
`leanprover/lean4:v4.37.0-rc2` at `97c12b4b3a30da846df0acb6ea9bedffa21428ea`.

```lean
import FirBlueprint.Targets.CapturedCorePrograms
open FirBlueprint.Targets.CapturedCorePrograms

def projectedLengthId : Lean.FVarId :=
  recursiveLengthDecl.params[0].fvarId
```

Closing an executable runner over the affine capture also fails on that
compiler. The runner itself compiles when it accepts the program as data.

```lean
import FirBlueprint.Targets.CapturedAffineDepth
open FirBlueprint.Targets.CapturedCorePrograms
open FirBlueprint.Targets.CapturedRealAlgorithms.Affine

def closedRunner (gas : Nat) (a b : UInt32) : Option Nat :=
  evaluate? capturedAffineNat gas a b
```

## Exact commands

First reproduce the retained project using its documented check script. Save
the minimal snippet above as the worktree-local
`.deps/talos-434/retained/ProjectionProbe.lean`, then from that project run:

```sh
lake env lean ProjectionProbe.lean
```

Both Lean Beam's module check and independent batch elaboration reproduce the
failure. The batch command exits with status 1.

For the recursive length probe, save the second snippet under
`.deps/tmp/LengthProjectionProbe.lean` in a prepared FIR worktree. Run
from that worktree's root with the usual FIR Lake cache exports.

```sh
export TMPDIR="$PWD/.deps/tmp"
make talos-setup
cd blueprint
lake build FirBlueprint.Targets.CapturedCorePrograms
lake env lean -R "$TMPDIR" "$TMPDIR/LengthProjectionProbe.lean"
```

For the affine case use the same commands with
`FirBlueprint.Targets.CapturedAffineDepth` and `AffineProjectionProbe.lean`.
The failing declaration is `closedRunner`, with the same unknown join point
and panic at `Lean.Compiler.LCNF.ExplicitBoxing:301:45`.

## Expected semantics

Projecting an identifier or a let node from a closed checked declaration should
compile, without changing its kernel value.

## Actual behavior

The frontend reported for all three definitions:
`compiler IR check failed ... Error: unknown join point 'block_0'`.
The isolated batch projection additionally reports an unreachable-code panic
in `Lean.Compiler.LCNF.Code.explicitBoxing.tryCorrectLetDeclType`.

The 4.37 probe reports the same unknown join point for
`projectedLengthId` and the same panic at `Lean.Compiler.LCNF.ExplicitBoxing:301:45`.

## Proof or differential evidence

The same definitions and the actual-program call-admission/execution theorem
check when the projections are noncomputable. No differing source or target
execution observation has been demonstrated.

## Semantic impact

This affects executable compilation of proof-side projections, not the input
LCNF or emitted Wasm. It is not evidence of an unsound theorem.

## Classification and triage

Reproducible upstream compiler/elaboration issue on the captured input.
The independent length capture narrows the failure to compilation of a
closed projection. The panic alone does not identify the first pass that
introduced malformed IR.

## Workaround

Keep these proof-only definitions noncomputable. The actual captured program
and production lowering are unchanged; kernel reduction still checks the
projection and call-shape equations.

On 4.37.0-rc2 the retained consumer also needs explicit `noncomputable def`
on `capacityId`, `initializerBody`, `mkEmptySite` and `mkEmptyContinuation`.
With the section alone, batch elaboration exited successfully but reported
panics in explicit boxing at all four definitions. The explicit modifiers
eliminate the panics while preserving the kernel proofs.

For the 4.37 length proof, marking the two machine-state abbreviations
explicitly `noncomputable` avoids the panic. In that case a surrounding
`noncomputable section` alone still emitted the panic even with exit code 0.

## Upstream tracking

none

## Resolution and regression

unresolved


For the affine runner, [`blueprint/Tests/CapturedAffine.lean`](https://github.com/ejgallego/lean-fir/blob/dcd05d809/blueprint/Tests/CapturedAffine.lean) passes the
checked definition's readback to `Affine.evaluate?`. The theorem
`Affine.evaluate_eq` applies that same runner to the original capture.
The executable checks include promotion on each input and a result above
the wasm32 word range.

The older proof and the files linked above were retired. The links show them at
the last commit that had them.

The files linked at `dcd05d809` were removed from the tree. The links show them at
the last archived commit that had them.
