---
id: FIR-BUG-wasm-none-nat-mul-div-mod-pow-headroom-storeview-mismatch
status: confirmed
classification: fir-semantics
lean-toolchain: leanprover/lean4:v4.37.1
lean-revision: 6be762c4573d467cf3159beda61a8e74cc269a36
phase: wasm
pass: none
discovered-by: refinement-proof
first-seen: 2026-12-26
reproduction: bugs/repro/NatHeadroomReplay.lean
regression: bugs/repro/nat-headroom.mjs
---

# Summary

Wide division (`Nat.div`), remainder (`Nat.mod`), and general power
(`Nat.pow`) still fail the binary headroom guarantee because their
wide paths allocate temporary heap buffers absent from the source
charge. The [Talos replays](repro/NatHeadroomReplay.lean) check all
three remaining traps on the actual compiled bytes, and each implies
failure of `Correct binaryModel` for both `tablePrimitives` and
`scalarPrimitives`.

Direct Comba `Int.mul` and single-allocation `Nat.shiftLeft` now
allocate only the final result (0 bytes for `Int.mul (-2^30) 1`, 40
bytes for `Nat.shiftLeft 1 31`), joining the short-quotient and
word-sized/single-bit power paths. Their Talos replays now check exact
returns at the original failing margins (`8` and `64` bytes free). See
the [allocation analysis](../docs/nat-arithmetic-allocation.md) for
resource bounds and a separate experiment using private storage.

## Minimal reproduction

Compile a two-argument wrapper around each private primitive. The caller
lends both heap operands for division and remainder. The other three calls take
two tagged values. The signed endpoint and one have raw words
`0x80000001` and `3`. The shift arguments have raw words `3` and `63`.
A dead byte array accounts for prior source allocation. It needs no address in the binary heap. Without the prior charge a small
source heap would not justify placing the cursor near the limit.

## Exact commands

Run from the worktree root on a 64-bit engine supporting 65,536 Wasm
pages. Each boundary trial starts fresh. The optional `--sweep` reuses an
instance per operation to test changing sizes and previous contents.

```sh
mkdir -p .deps/tmp .deps/nat-headroom
export TMPDIR="$PWD/.deps/tmp"
export LAKE_CACHE_DIR="$(bash scripts/fir-lake-cache-path.sh)"
export LAKE_ARTIFACT_CACHE=true LAKE_RESTORE_ARTIFACTS=true
lake -Kjobs=2 build Fir.Compiler.ContractProbes Fir.Compiler.PrimitiveHost Fir.Compiler.NatBankPlan
lake env lean -j2 --root=bugs/repro -o .deps/nat-headroom/NatHeadroom.olean --run bugs/repro/NatHeadroom.lean
node bugs/repro/nat-headroom.mjs --sweep
make talos-setup
lake -d .deps/talos-434/project -Kjobs=2 build FirTalos.Binary.NatHost FirTalos.Binary.NatBankWalk
export LEAN_PATH="$PWD/.deps/nat-headroom${LEAN_PATH:+:$LEAN_PATH}"
lake -d .deps/talos-434/project env lean --root=bugs/repro -o .deps/nat-headroom/NatHeadroomBinary.olean bugs/repro/NatHeadroomBinary.lean
lake -d .deps/talos-434/project env lean -M 5000 --root=bugs/repro -o .deps/nat-headroom/NatHeadroomReplay.olean bugs/repro/NatHeadroomReplay.lean
```

For the experiment only, continue in the same shell.

```sh
lake -d .deps/talos-434/project env lean -M 5000 --root=bugs/repro -o .deps/nat-headroom/NatPrivateWorkspace.olean bugs/repro/NatPrivateWorkspace.lean
lake -d .deps/talos-434/project env lean --root=bugs/repro bugs/repro/NatBankSelection.lean
lake -d .deps/talos-434/project env lean --root=bugs/repro bugs/repro/NatMixedBanks.lean
node bugs/repro/nat-mixed-banks.mjs
node bugs/repro/nat-headroom.mjs --private --sweep
```

## Expected semantics

`NoExhaustionWithinHeadroom` excludes exhaustion given a legal input,
a related start and a headroom witness. The binary model requires
`SmallRun` and the cursor bound. `Correct` quantifies over related hosts
(`Hosts`). The import-free binary headroom predicate has no `Frugal`
premise.

## Actual behavior

Let d = 2⁶⁴ + 1 and x = d × 2⁶⁴ + 1. Sizes are bytes. Growth is the
change in the cold cursor on a successful call. A cursor at 2³² is
unrepresentable, so filling the remaining bytes exactly also fails.

| Expression | Result | Source growth | Old growth | Current growth | Smallest tested margin | Outcome there |
| --- | ---: | ---: | ---: | ---: | ---: | --- |
| 2⁶⁵ / d | 1 | 0 | 48 | 0 | 16 | Returns |
| (d + 1) % d | 1 | 0 | 48 | 0 | 16 | Returns |
| 2³³ | 8,589,934,592 | 52 | 80 | 40 | 56 | Returns |
| Int.mul (−2³⁰) 1 | −2³⁰ | 0 | 40 | 0 | 8 | Returns |
| Nat.shiftLeft 1 31 | 2³¹ | 51 | 80 | 40 | 56 | Returns |
| x / d | 2⁶⁴ | 56 | — | 96 | 64 | Exhausts |
| x % d | 1 | 0 | — | 48 | 8 | Exhausts |
| 3⁴¹ | 36,472,996,377,170,786,403 | 56 | — | 88 | 64 | Exhausts |

All 50 regression trials across the fixed paths (including `Int.mul` and
`Nat.shiftLeft` on immediate, wide, negative, and zero-shift boundaries)
pass with 0 marked exhaustion traps, and the V8 mixed sweep checks
24,256 calls (17,605 allocation bounds). Of 12 trials on the three
remaining wide fallback rows (`x / d`, `x % d`, `3⁴¹`), 6 trap: their
result-only costs are 48, 0, and 48 bytes, while they allocate 96, 48,
and 88 bytes and succeed with eight more bytes each.
For the remainder even a headerless two-limb buffer needs 16 bytes.
`mod_wide_no_workspace` proves that an eight-byte margin is possible
under the full certificate.

## Proof or differential evidence

* [Source](repro/NatHeadroom.lean) checks Tier 1 acceptance and compiles
  import-free artifacts. Lean proves `PublicImported`, the result at
  step seven, `SmallRun` at all times and legality for accepted entries.
* [Binary starts](repro/NatHeadroomBinary.lean) use the model's packing
  and extend it with zeros. Given acceptance, a compiled entry and
  space for the report and floor, they supply headroom certificates
  for the six division, remainder and power inputs. The base is
  2³² − 2²⁰ − 8. The original margins are 16, 16 and 64. The wider margins are 64, 8 and 64.
* [Host](../integration/talos/FirTalos/Binary/NatHost.lean) proves both
  laws for modules whose well-formed requests are private binary natural
  operations. The generic leaf host has a separate
  [exact-fit obstruction](FIR-BUG-contract-binary-heap-leaf-exact-fit.md).
* [Talos replays](repro/NatHeadroomReplay.lean) prove acceptance of all
  five wrappers and equate the sparse Talos stores with actual binary
  initialization. The seeds place the two lent objects using the leaf
  allocator at page 34, clear of either report layout. They preserve the
  caller’s two shares. The other seeds have no live heap objects.
  The source heaps for multiplication and shift initially cost 1,048,576
  and 1,048,524 bytes. Their dead byte arrays have lengths 524,264 and
  524,238. `table_hosts` proves that every well-formed request in each
  wrapper takes the scalar branch of `tableHostIn`. The `hostCost` guards
  check its cursor growth on the five seeds before extension.
  `int_not_correct`, `shift_not_correct`, `power_not_correct`,
  `division_not_correct` and `remainder_not_correct` each take a single
  Boolean equality as evidence. It checks compilation,
  typed export, decoding, closed imports, report placement, emitted code,
  seed size and a Talos trap with the exhaustion marker. The report does
  not overflow. The five closed evaluations use `#guard` separately from the
  kernel proofs. No native evaluation axiom is added.
* [Engine](repro/nat-headroom.mjs) compares the exported result against
  Lean and BigInt, checks the header and borrowed input bytes and reads
  the frontier. The mixed sweep covers 17,640 calls per configuration,
  including 42 pairs requiring two quotient corrections. The three
  historical inequalities in `LinkerNatMulDiv.lean` alone establish no
  execution and the old 17- and 53-byte margins were misaligned.

## Semantic impact

Each of the five runs violates the no-exhaustion clause by computation.
The unconditional equalities for the five closed replays have not been
proved in the kernel. The witnesses concern `Correct`. They do not depend
on the `Supported` premise used for compiler coverage.

## Classification and triage

Keep the source contract fixed. The remaining helpers reserve scratch
bytes absent from the source charge. Recycling a temporary after the call
can reduce a later allocation, but cannot undo the initial failure.

## Proposed emitter repairs

Keep the budget unchanged. On cold empty lists allocate only a final
heap result. On reuse, preserve the free lists and fully initialize the
selected block. Leave borrowed operands intact, including for identities.

* **Int.mul.** In [`intMulFunction`](../Fir/Wasm/Emit/ResidentNatArithmetic.lean)
  both magnitudes and their product are immediate for the endpoint.
  `Int.ofNat` boxes +2³⁰, then `Int.neg` returns the negative tag and the
  helper releases the box. Returning that tag before conversion fixes
  only this case. With boxed 2³¹ times zero the cursor still grows by 40.
  With −2⁶⁵ times 2⁶⁵ it grows by 208 for a 56-byte result. Instead
  specialize the [Comba passes](../Fir/Wasm/Emit/ResidentNatMultiplication.lean)
  to read integer magnitudes directly via `integerCount/Low/High`.
  Validate both inputs, XOR signs, normalize zero and return tags for
  [−2³⁰, 2³⁰−1]. Use the dry pass for the exact count, allocate one
  signed block, then write the magnitude and final sign. Eliminate
  the two `Int.natAbs` calls and the natural and positive intermediates.
* **Nat.shiftLeft.** Replace the `Nat.pow` and `Nat.mul` calls in
  `shiftLeftFunction`. Validate both inputs and retain the zero shortcut.
  For x > 0 check the output width before narrowing the count. Return
  a tag if log₂(x) rounded down plus n is below 31. Otherwise allocate
  ⌊(log₂(x) + n)/64⌋ + 1 limbs. Write n / 64 whole zero limbs, then
  stream the input with carry for n % 64 bits. Handle zero residual
  shift separately and write a final carry only when nonzero.
  (2⁶⁴ + 1) shifted by 64 currently grows by 104 for a 56-byte result.
* **Nat.div, Nat.mod, Nat.pow.** Keep the direct paths. The three
  failing examples respectively need 48, 48 and 40 extra bytes today.
  The experiment below uses one private 512 KiB remainder slot for
  long division and two alternating 1 MiB product slots for high-to-low
  exponentiation. Reset the selector on entry. Publish only a tag or
  an exact copy of a private result. No slot may reach the free lists.
  Production use still needs placement alongside static data and
  proofs of the actual loops' bounds, initialization and live operands.
  The layout and frame lemmas alone do not discharge these obligations.

## Workaround

[Private workspace](repro/NatPrivateWorkspace.lean) links three isolated
test modules with a larger prefix and encodes the specialized helpers
after validation. They pass 37 boundary calls, including the failing
margins. Talos returns the correct results at the same three frontiers
and argument addresses, with 48, 0 and 48 bytes of growth for division,
remainder and power. The [selection matrix](repro/NatBankSelection.lean)
also exercises dead declarations and power retained by a shift. A
[mixed program](repro/NatMixedBanks.lean) keeps a published remainder live
while power uses the same workspace. General linking still uses the original
layout.

## Upstream tracking

None.

## Resolution and regression

`1316ab1cc` fixed natural multiplication and several operand aliases. `8ffe4bb77`
removed the remainder buffer for short quotients. `bf0f07f49` added direct
power construction. Direct Comba `Int.mul` (`ResidentNatMultiplication.integerFunction`)
and single-allocation `Nat.shiftLeft` (`shiftLeftLimbs`) eliminate all
intermediate heap allocations for those two helpers; their Talos replay
diagnostics in `bugs/repro/NatHeadroomReplay.lean` are now return checks
and `bugs/repro/nat-headroom.mjs` checks 50 regression trials (0 traps)
plus 24,256 mixed calls. Keep the three remaining wide probes (`Nat.div`,
`Nat.mod`, `Nat.pow`) as diagnostics while those fallbacks remain. As each
fallback is fixed, replace its trap diagnostic with a return check on the
same compilation and input.
