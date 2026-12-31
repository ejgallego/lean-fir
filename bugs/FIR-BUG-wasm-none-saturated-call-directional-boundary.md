---
id: FIR-BUG-wasm-none-saturated-call-directional-boundary
status: candidate
classification: wasm-adapter
lean-toolchain: leanprover/lean4:v4.37.0-rc2
lean-revision: 97c12b4b3a30da846df0acb6ea9bedffa21428ea
phase: wasm
pass: none
discovered-by: proof
first-seen: 2026-12-15
reproduction: docs/lcnf-semantics-spec.md
regression: none
---

# Summary

W6 asks for directional ABI refinement at a saturated call where the compiler accepts Lean-compatible object kinds.

## Minimal reproduction

Capture the first input in a binary projection returning its second input.
The caller supplies that input through a general object local. Independently
narrow the corresponding parameter or the caller's result binder to a tagged
value. Use the two immediate tags 11 and 23. The closure originates inside
the program and there are no external calls.

## Exact commands

From a checkout with the repository toolchain and dependencies, use the
cache environment in AGENTS.md for the direct Lake command.

```sh
make talos-setup
make blueprint-targets
cd blueprint
lake build FirBlueprint.Targets.ObjectCompiledRun
lake env lean Tests/ObjectBoundary.lean
```

## Expected semantics

Both executions should return the second tag. A proof route intended to
cover all such applications would need to construct the call evidence
for the actual callee and the value passed to it.

## Actual behavior

All four choices pass support and compilation and return 23 on both machines.
The Wasm caller stack suffix survives. When the receiving parameter is
tagged, the static argument kind is still general. When only the binder is
tagged, the effective result of the callee is general.

## Proof or differential evidence

`compileClosureCandidateAt` uses object-family compatibility for the supplied
arguments and callee result. `SaturatedClosureCallResolution.argumentsRefine`
and `targetResultRefines` require the directional test. A general object
kind is compatible with a tagged kind but does not refine it. The fixed
capture is a general object in all four cases.

[The reached call](https://github.com/ejgallego/lean-fir/blob/dcd05d809/blueprint/FirBlueprint/Targets/ObjectBoundaryReached.lean)
proves support, lowering, finite safety at the call, reconstruction, the
presence of the matcher and successful source return. Its theorem
`reached_boundary` excludes ordinary source admission whenever either
receiver is tagged. [The admission criterion](https://github.com/ejgallego/lean-fir/blob/dcd05d809/blueprint/FirBlueprint/Targets/ObjectBoundaryMatcher.lean)
shows that a constructor schema yields the same answer.
[Compiler acceptance](https://github.com/ejgallego/lean-fir/blob/dcd05d809/blueprint/FirBlueprint/Targets/ObjectAccepted.lean)
constructs the checked compilation and the entry condition for both
encodable inputs. Capture itself is outside current-step admission even
with the forty-byte reserve. [Parameter erasure](https://github.com/ejgallego/lean-fir/blob/dcd05d809/blueprint/FirBlueprint/Targets/ObjectPhysicalErasure.lean)
proves that changing the receiving parameter alone preserves the physical
module, hosts and initial store. With a general result binder, this gives
Wasm return for all encodable inputs and any caller stack suffix.

[The complete run](https://github.com/ejgallego/lean-fir/blob/dcd05d809/blueprint/FirBlueprint/Targets/ObjectCompiledRun.lean)
now covers all four configurations on encodable tags. The two nested tests
and the internal projection give a sharp Wasm fuel cutoff of four. The
first test leaves the closure live, the second consumes it and the
projection reads its saved field. The heap cursor advances by forty bytes,
the original address is freed and the second tag is returned at the
binder's effective kind. The result holds with arbitrary external
providers and caller stack suffixes.

The sixteen executable cases include zero and the maximum immediate tag.
They check source exhaustion at seven and success at eight, Wasm exhaustion
below four and success at four and sixty-four, and the canonical freed
header at the original address.

## Semantic impact

This concerns the scope of the proposed `closure-call-closure` proof.
The statement is under review. The example identifies a limit of the current admission
rule. The intended public theorem and its input domain remain under review.

## Classification and triage

Candidate proof interface mismatch at the compiler and Talos boundary.
The earlier compiler change in
[FIR-BUG-wasm-none-generic-object-family-closure-call-admission](FIR-BUG-wasm-none-generic-object-family-closure-call-admission.md)
deliberately permits these compatible calls. Any broader proof would need
to justify the actual transferred values at the receiving kinds.

## Workaround

None. Keep the existing contracts and dispatcher unchanged.

## Upstream tracking

None.

## Resolution and regression

Unresolved. The executable fixture records the supported calls.

## Named receiver with an allocated operand

[PapSource](https://github.com/ejgallego/lean-fir/blob/dcd05d809/blueprint/Tests/PapSource.lean) separates the same two
requirements for a named receiver. The fresh UInt64 box is a heap
object for every payload. The local compiler kind is `.tobject` and
the receiving formal is `.object`. Applying `resolution_iff_refinement`
at this exact source call proves that no `SaturatedClosureCallResolution`
exists, even with the target selected and parameters bound. Independently,
the descriptor for the fixed capture fails `ClosureAllocationAbiCompatible`.
The proof recovers the narrower kind from the source allocation. Under
the numeric prefix hypotheses it reaches the callback. This is a coverage gap in the proof.
Both compiled executions in the test return the expected box.

Run `make blueprint-targets` for the complete control, including both
lowerings and the original positional argument tests.

The files linked at `dcd05d809` were removed from the tree. The links show them at
the last archived commit that had them.
