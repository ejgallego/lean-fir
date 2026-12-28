---
id: FIR-BUG-wasm-none-nat-mul-div-mod-pow-headroom-storeview-mismatch
status: confirmed
classification: fir-semantics
lean-toolchain: leanprover/lean4:v4.37.1
lean-revision: 057bd412764ef4bbdffaecd59c0a005a7fb161e8
phase: wasm
pass: none
discovered-by: refinement-proof
first-seen: 2026-12-26
reproduction: integration/talos/FirTalos/Binary/LinkerNatMulDiv.lean
regression: bugs/repro/nat-headroom.mjs
---

# Summary

Wide Wasm-resident `Nat` arithmetic helpers in
`Fir/Wasm/Emit/ResidentNatArithmetic.lean` (`Nat.div`, `Nat.mod` for multi-limb
divisors, and `Nat.pow`) still allocate temporary scratch `Natural` heap objects
that are neither modeled by `Fir.Compiler.Primitives.leafHost`
(`scalarExternalTarget`) nor charged by `Fir.Compiler.Contract.objectBytes` /
`reservedBytes` / `SmallRun`.

**Partially fixed in `1316ab1cc` (`3aa3b6e0e`):** `Nat.mul`
(`Fir/Wasm/Emit/ResidentNatMultiplication.lean`) now determines the exact output
limb count before allocation and allocates once at the exact final result extent
with zero scratch overhead and zero operand aliasing (`1 * x` and `x * 1` return
fresh copies for heap naturals). Single-limb `Nat.div`/`Nat.mod` also allocate
zero remainder scratch, and operand aliasing on `x % 0`, `x / 1`, and `x % d`
(`x < d`) is fixed. Multi-limb `Nat.div`/`Nat.mod` (one `nb`-limb remainder
buffer) and `Nat.pow` (transient `factor`/`result` scratch) remain open.

## Minimal reproduction

Compile a two-argument wrapper around each private primitive. Lend the
two heap operands to division and remainder. Power takes two tagged
values. Use a dead byte array to account for earlier allocation in the
source heap. It needs no address in the binary heap. This matters because
a tiny initial source heap alone cannot justify a near-limit cursor.

## Exact commands

Run from the worktree root on a 64-bit engine that supports 65,536 Wasm
pages. Each trial uses a fresh instance. No Wasm bytes are patched.

```sh
mkdir -p .deps/tmp .deps/nat-headroom
export TMPDIR="$PWD/.deps/tmp"
export LAKE_CACHE_DIR="$(bash scripts/fir-lake-cache-path.sh)"
export LAKE_ARTIFACT_CACHE=true LAKE_RESTORE_ARTIFACTS=true
lake build Fir.Compiler.ContractProbes Fir.Compiler.PrimitiveHost
lake env lean --root=bugs/repro -o .deps/nat-headroom/NatHeadroom.olean --run bugs/repro/NatHeadroom.lean
node bugs/repro/nat-headroom.mjs
make talos-setup
lake -d .deps/talos-434/project build FirTalos.Binary.BinaryModel
LEAN_PATH="$PWD/.deps/nat-headroom${LEAN_PATH:+:$LEAN_PATH}" lake -d .deps/talos-434/project env lean --root=bugs/repro bugs/repro/NatHeadroomBinary.lean
```

## Expected semantics

`NoExhaustionWithinHeadroom` excludes exhaustion given a legal input,
a related start and a headroom witness. The last condition includes
`Hosts`, `Frugal` and `SmallRun` in addition to the cursor inequality.

## Actual behavior

| Expression | Result | Source growth | Cursor growth | Last failing margin tested | First successful margin tested |
| --- | ---: | ---: | ---: | ---: | ---: |
| 2⁶⁵ / (2⁶⁴ + 1) | 1 | 0 | 48 | 48 | 56 |
| (2⁶⁴ + 2) % (2⁶⁴ + 1) | 1 | 0 | 48 | 48 | 56 |
| 2³³ | 8,589,934,592 | 52 | 80 | 80 | 88 |

All sizes are in bytes. Division and remainder allocate a two-limb
remainder buffer even when returning an immediate. Power holds two
40-byte blocks while multiplying the factor 2³² by 2. At the exact
end of memory a Wasm32 cursor cannot represent the next position.

## Proof or differential evidence

* [Source](repro/NatHeadroom.lean) checks Tier 1 acceptance and compiles
  import-free artifacts. Lean proves the private metadata satisfies
  `PublicImported`, the result at step seven and `SmallRun` at all times.
  For any accepted compilation the inputs satisfy `LegalInput`.
* [Binary starts](repro/NatHeadroomBinary.lean) uses the model's packing
  and extends it with zeros. Given acceptance, a compiled entry and room
  for the report region, it constructs related full-size starts with
  16 bytes free for division and remainder and 64 for power. All cursors
  are aligned. With base 2³² − 2²⁰ − 8 the initial heap charges of
  1,048,568 and 1,048,524 bytes suffice. The host laws remain premises.
* [Engine](repro/nat-headroom.mjs) reads the operands and results from
  Lean. Of 28 calls, 10 produced marked exhaustion. The 18 successful
  calls agreed with independent BigInt arithmetic and preserved borrowed
  inputs. Multiplication used 40 bytes. Both single-limb controls used zero.
* The three inequalities in `LinkerNatMulDiv.lean` are arithmetic checks.
  The original margins of 17 and 53 bytes leave misaligned cursors.

## Semantic impact

The engine failures are reproducible. A counterexample to `Correct`
still requires a suitable host and a matching Talos exhaustion behavior.
The [exact-fit host case](FIR-BUG-contract-binary-heap-leaf-exact-fit.md)
prevents using the generic leaf host directly. It does not exclude every host.

## Classification and triage

Keep the existing contract while evaluating how to eliminate the scratch
allocation. Charging temporary storage instead would change the promised
budget and still require accounting for cursor and free-list changes.

## Workaround

Immediate and exact-allocating subsets (two-immediate `Nat.mul`/`Nat.div`/`Nat.mod`,
32-bit `smallMulBody`, zero-operand `Nat.mul`/`Nat.div`/`Nat.mod`, zero-exponent
and immediate-result `Nat.pow`, and both `mulCallSiteRewrite` /
`modCallSiteRewrite` fast paths) do not allocate transient scratch and are
proved directly in `integration/talos/FirTalos/Binary/LinkerNatMulDiv.lean`.

## Upstream tracking

none

## Resolution and regression

Partially fixed in `1316ab1cc` (`3aa3b6e0e`): `Nat.mul` exact-size allocation
and zero operand aliasing (`1 * x`, `x % 0`, `x / 1`, `x % d` for `x < d`) are
resolved; multi-limb `Nat.div`/`Nat.mod` divisor-sized remainder buffer and
`Nat.pow` transient scratch remain open.
