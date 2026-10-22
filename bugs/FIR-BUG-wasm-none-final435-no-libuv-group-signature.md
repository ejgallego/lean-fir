---
id: FIR-BUG-wasm-none-final435-no-libuv-group-signature
status: fixed
classification: upstream-drift
lean-toolchain: leanprover/lean4:v4.35.0
lean-revision: eb6cafb7290e8bd5f2937522d8d804f58f02bafc
phase: wasm
pass: none
discovered-by: invariant-check
first-seen: 2026-10-22
reproduction: integration/lcnf-c-wasm/setup-emscripten.sh
regression: integration/lcnf-c-wasm/test-final435-runtime-patch.sh
---

# Summary

Final Lean 4.35's no-libuv osGetGroup definition omits the public ABI argument.

## Minimal reproduction

Compile final stage0/src/runtime/uv/system.cpp without libuv: the header declares
lean_uv_os_get_group(uint64_t gid), while the unsupported-platform definition
has no arguments. The libuv-enabled definition already has the argument.

## Exact commands

In the isolated final-4.35 qualification child with its exact toolchain profile:
`bash integration/lcnf-c-wasm/setup-emscripten.sh`.

## Expected semantics

The no-libuv stub has the same C ABI as its header and Lean UInt64 argument,
and retains the existing unsupported-operation assertion.

## Actual behavior

Emscripten rejects system.cpp:636 for conflicting types; system.h:26 is the
previous declaration. Matching C runtime qualification cannot complete.

## Proof or differential evidence

The pristine final commit and installed/source runtime header were authenticated.
The failure occurs before archive creation or any guest invocation.

## Semantic impact

No-libuv builds are blocked. No successful OS behavior or FIR runtime observation
is supplied by the stub, and no Lean/FIR semantic change is needed for its ABI.

## Classification and triage

Upstream final-release no-libuv ABI mismatch, independent of FIR lowering.
ROOT-TALOS-20261022-002 approves only the argument and explicit discard.

## Workaround

A final-specific, exact-source authenticated one-file compatibility patch.

## Upstream tracking

none

## Resolution and regression

The authenticated final-only patch and matching no-libuv Emscripten runtime/Init/Std
archive rebuild pass. Replay, pristine application, wrong revision/header/patch,
changed signature, extra tracked edits and untracked source controls pass.
Only the unsupported stub argument/discard changes; its assertion is untouched.
The old 4.33/4.34 two-file patch remains separate; Loop.alive is untouched.
