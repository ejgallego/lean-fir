---
id: FIR-BUG-wasm-none-usize-host-ownership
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

Both JavaScript hosts report a freshly boxed small `USize` as shared.

## Minimal reproduction

Box 41 as `USize`, observe `isShared`, release the box and return the flag.
Repeat with UInt64 as a control. The payload fits both 32 and 64 bits.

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

## Expected semantics

The source runtime and pinned Lean `lean_box_usize` allocate a heap cell
even at 41. A fresh cell has one owner, so the flag is 0.

## Actual behavior

The Wasm hosts tag this payload and return 1. The source returns 0.
The UInt64 control returns 0 on all three paths.

## Proof or differential evidence

On `99d644083`, both ordinary and filtered lowering give these answers.
Lean checks `WasmSupported` for the hand-built inputs. The two validation
APIs execute the generated module with its generated manifest. The
concrete validation gate accepts these inputs.

A separate Lean capture that boxes and unboxes a USize through polymorphic identity
preserved 0, 41 and 65535 on native Lean, the source interpreter, Talos,
both JavaScript hosts and linked Wasm. That program never inspects
sharing. The `isShared` discrepancy above uses hand-built IR.

## Semantic impact

A scalar round trip can preserve the payload while violating the ownership test.
The result concerns the JavaScript host boundary. It establishes no
discrepancy in the resident linker, the Talos model or Lean-generated code.

## Classification and triage

Check the shared representation decision across both hosts and invocation
encoding. The source fix in FIR-BUG-impure-none-usize-box-tagged still holds.

## Workaround

None.

## Upstream tracking

None.

## Resolution and regression

Fixed in `integration/talos/artifact/concrete-host.mjs` and `scripts/wasm_semantic_host.mjs` by excluding `"usize"` from tagged boxing/unboxing so `box("usize", v)` always allocates a heap scalar cell and `unbox("usize", ref)` reads the heap cell (matching `lean_box_usize` and the FIR source runtime). Verified with `bugs/repro/Ownership.lean` + `bugs/repro/ownership.mjs` (both ordinary and filtered lowerings agree `0` across source, semantic host, and concrete host) and unit regressions in `integration/talos/artifact/test-concrete-initial-runtime.mjs` and `integration/talos/artifact/test-semantic-host.mjs`.
