---
id: FIR-BUG-wasm-none-concrete-closure-take
status: fixed
classification: wasm-adapter
lean-toolchain: leanprover/lean4:v4.37.0-rc2
lean-revision: 97c12b4b3a30da846df0acb6ea9bedffa21428ea
phase: wasm
pass: none
discovered-by: differential-test
first-seen: 2026-12-21
reproduction: bugs/repro/Ownership.lean
regression: bugs/repro/ownership.mjs
---

# Summary

The concrete JavaScript host exposes an exclusive capture when a shared
closure supplies it to a callback.

## Minimal reproduction

Box 41 as UInt64. Partially apply a function to this box, retain the closure
once, then apply it to an erased argument. The callback reads `isShared` on
the capture, releases it and returns the boxed flag. The caller releases
the remaining closure reference and unboxes the result. Omit the retain
and final release for the exclusive control.

A second input comes from Lean itself. In `bugs/repro/CapturedPair.lean`,
`twice` applies one partially applied update to 1 and then to 2. Each call
must return its own pair. The first and second projections read 1 and 2.
`once` is the single-use control.

## Exact commands

From the repository root with the toolchain cache environment in AGENTS.md,
run both ownership checks. The last command exits with status 1 while any
comparison disagrees.

```sh
export TMPDIR="$PWD/.deps/tmp"
mkdir -p "$TMPDIR"
lake build +Fir.Wasm.Emit.Examples:olean
lake env lean --run bugs/repro/Ownership.lean "$TMPDIR/ownership"
node bugs/repro/ownership.mjs "$TMPDIR/ownership"
```

For the Lean capture, run the following separately in the same environment.
The final command also exits 1 while any comparison disagrees.

```sh
lake build +Fir.Compiler.LCNF:olean +Fir.LeanIR.Interpreter:olean \
  +Fir.Wasm.Emit.ResidentLinker:olean +Fir.Wasm.Emit.Manifest:olean \
  +Fir.Wasm.Emit.ClosureDispatch:olean
export FIR_OWNERSHIP_OUT="$TMPDIR/captured-pair"
lake env lean bugs/repro/CapturedPair.lean
node bugs/repro/captured-pair.mjs "$FIR_OWNERSHIP_OUT"
```

## Expected semantics

A shared take spends one closure reference and retains each heap capture.
The remaining closure and the callback each own the capture, so the flag
is 1. A last-owner take transfers it with no increment and the flag is 0.

## Actual behavior

The retained case returns 0 through `ConcreteHost`. Its matching and projection
methods read the fields without transferring ownership. `SemanticHost` and
the source return 1. All three return 0 for the direct call.

On the captured program the concrete host leaves the shared closure count
at 2 and the captured pair count at 1. Both invocations update the same
pair in place. Releasing the results frees it before the projection reads
its field. Both projections fault with `deadObject`. The direct control
returns 1.

## Proof or differential evidence

On `99d644083`, both ordinary and filtered lowering give these answers.
Lean checks `WasmSupported` for the hand-built inputs. The two validation
APIs execute the generated module with its generated manifest. The
concrete validation gate accepts these inputs.

For the captured program, the FIR interpreter, semantic host and fully
linked Wasm with zero imports agree on 1, 1 and 2 under both lowerings.
A separate native Lean run and the Talos concrete execution agree as well.
The executable repro checks the interpreter and both JavaScript hosts
against the Lean definitions and checks the linked exports separately.

## Semantic impact

The callback can branch on a false claim of exclusive ownership.
The observed fault occurs in the concrete JavaScript validation host.
The linked executions are controls for this program only.

## Classification and triage

Track the concrete artifact adapter separately from the earlier semantic
host fix in FIR-BUG-wasm-none-closure-application-ownership.

## Workaround

None.

## Upstream tracking

None.

## Resolution and regression

Fixed in `integration/talos/artifact/concrete-host.mjs` by tracking active closure applications in `pendingClosureApplications` during `closureMatches` (releasing exclusive closures and decrementing/retaining captures for shared closures, mirroring `Fir/Wasm/Concrete/ClosureRuntime.lean` and `scripts/wasm_semantic_host.mjs`) and projecting from the snapshot in `closureProj`. Verified with `bugs/repro/Ownership.lean` + `bugs/repro/ownership.mjs`, `bugs/repro/CapturedPair.lean` + `bugs/repro/captured-pair.mjs` (all ordinary and filtered lowerings agree across source, semantic host, concrete host, and linked Wasm), and exclusive/shared/double-call regressions in `integration/talos/artifact/test-concrete-closure-dispatch.mjs`.
