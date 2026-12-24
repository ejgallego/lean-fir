---
id: FIR-BUG-wasm-none-manifest-tagged-bits32-range
status: fixed
classification: wasm-adapter
lean-toolchain: leanprover/lean4:v4.37.0-rc2
lean-revision: 97c12b4b3a30da846df0acb6ea9bedffa21428ea
phase: wasm
pass: none
discovered-by: adversarial-review
first-seen: 2026-12-24
reproduction: Fir/Wasm/Emit/Command.lean
regression: integration/talos/artifact/FirWasmSourceExample.lean
---

# Summary

At `9f399cd35`, the manifest command permits a raw tagged payload outside the Wasm32 31-bit
immediate range. The concrete host preserves it as a persistent promoted tag,
but the resident Nat helpers now accept only 31-bit immediates and ordinary
counted natural objects, so a supported numeric entry traps on the admitted
argument.

## Minimal reproduction

```lean
import Fir.Wasm.Emit.Command

def probeNatAdd (left right : Nat) : Nat := left + right

#fir_wasm_emit probeNatAdd with [tagged(2147483648), tagged(1)] to ".deps/review/probe.wasm"
```

The command succeeds. Its manifest declares two `tobject` parameters and
records the first argument as `{"kind":"tagged","payload":"2147483648"}`.
`Command.elabArgument` accepts tagged values through `UInt64.max`, and the
manifest ABI check accepts any object-like tagged value.

## Exact commands

Save the example as `.deps/review/Probe.lean` and use the worktree Lake cache.

```sh
lake build Fir.Wasm.Emit.Command Fir.Wasm.Emit.Examples
lake env lean .deps/review/Probe.lean
FIR_CHECK_JOBS=4 bash integration/talos/artifact/check.sh
```

The standalone example is expected to fail at the literal after the repair.

## Expected semantics

Under the bits32 contract, an explicit tagged payload must be at most
`2^31 - 1`. Reject an out-of-range tagged invocation at the manifest/argument
boundary. A numerically large `Nat` remains valid when represented by an
ordinary counted natural object.

## Actual behavior

`ConcreteHost.encodeTagged(2^31)` creates a persistent `.natural` with
`promotedTagMarker` (marker 1). Calling the exact-head resident numeric
`fir_example_Nat_addCaller` with that word and tagged 1 traps with
`WebAssembly.RuntimeError: unreachable`. B4's `validateNaturalFunction` no
longer accepts the promoted marker.

The same resident operation succeeds for `host.allocateNatural(2^31)` plus
tagged 1: the input is an ordinary nonpersistent natural with
`bigNaturalMarker` (marker 2), and the result is the counted natural
`2^31 + 1`.

## Proof or differential evidence

The original generated invocation manifest preserves the out-of-range
tagged payload. The resident consumer traps on it
and succeeds on the equivalent large Nat encoded as a normal heap natural.
The base `fb5a9d19d` resident validator had a promoted-tag acceptance branch.

## Semantic impact

The invocation-admission API promises raw `tagged(n)` arguments with a
UInt64 range check, but the bits32 numeric consumer cannot process payloads
above `2^31 - 1`. The producer must either enforce the narrower explicit-tag
contract before emission or preserve the supported representation through
resident numeric consumers.

## Classification and triage

The explicit tag producer used the width of its Lean storage field. The
Wasm32 representation only has 31 bits available after the tag bit.

## Workaround

Pass large Nat values through an initial runtime as counted natural objects.

## Upstream tracking

None. This is local to FIR's Wasm invocation format.

## Resolution and regression

`tagged(n)` checks `Impure.maxTaggedPayload`. The manifest checks the same
bound for both argument APIs and for references nested in the initial heap.
`nat(n)` uses `Impure.literal` to choose a tag or allocate a counted natural.

The command regression rejects the first oversized tag. The concrete source
probe passes `nat(2147483648)` and `tagged(2147483647)` through the compiled
`firstNat` entry and checks the heap result. A focused replay using this
initial runtime returned 2147483649 from resident `Nat.add` with operand 1.
The resident numeric suite still tests rejection of the obsolete marker.

The first full artifact run after adding the bound exposed an old invocation
fixture using `UInt32.size`. The manifest corpus now exercises the maximum
representable tag and checks rejection of that earlier payload. The direct
resident object-case test still checks the wide comparison independently
of manifest construction.

The JavaScript entry points at `5228f35a7` still accepted oversized
tags passed directly to `host.encode("tobject", { kind: "tagged", payload })`.
At `2^31` both hosts returned a handle. The concrete host allocated 40 bytes
with the obsolete persistent marker. At `2^64` the semantic host preserved
the invalid number and the concrete host read it back as zero.

Both host adapters now check a single Wasm32 bound at argument and runtime
decoding and at direct encoding. The object-case test writes a raw historical
header only for the wide comparison regression. The first large natural
goes through `allocateNatural` and has an ordinary reference count.

At `fed2cae7e`, calling `loadInitialRuntime` on an existing host advanced
the cursor from 1024 to 1112 before a bad nested tag failed. Layout
construction now encodes immediate fields before allocating any blocks.
The host test checks the cursor, allocation list and location map after
rejected constructor and array fields.
