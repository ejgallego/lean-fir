# Natural arithmetic under the binary heap budget

28 December 2026

**Keep the current contract and allocator.** Ship the direct-result paths
and keep the wide fallback bug open. The next design decision is whether
to reserve private space for modules that retain wide arithmetic. The
test linker demonstrates the relevant memory trade-off. Its code is
isolated from the production pipeline.

## What fails

The source charges the result of a private natural operation. The binary
helper can also hold a temporary object or reuse a released block. A
released block is available only at the right size and only after an
earlier allocation has succeeded. Even a temporary that is freed on every
successful return can cause a forbidden exhaustion on the first call.

The [reproduction](../bugs/FIR-BUG-wasm-none-nat-mul-div-mod-pow-headroom-storeview-mismatch.md#exact-commands)
uses a legal source heap with a dead byte array representing earlier
allocation. The target starts near the Wasm32 limit. Its aligned cursor
satisfies the existing bound with base 2³² − 2²⁰ − 8. Space at a frontier
is measured to 2³². Storing that value as the next frontier is impossible.

Let d = 2⁶⁴ + 1 and x = d × 2⁶⁴ + 1. Each growth column measures bytes
on a successful call with empty free lists. The last column uses the
specified tighter margin.

| Call | Source charge | Before | Current | Private trial | Margin | Current → trial |
| --- | ---: | ---: | ---: | ---: | ---: | --- |
| 2⁶⁵ / d | 0 | 48 | 0 | 0 | 16 | 1 → 1 |
| (d + 1) % d | 0 | 48 | 0 | 0 | 16 | 1 → 1 |
| 2³³ | 52 | 80 | 40 | 40 | 64 | 2³³ → 2³³ |
| x / d | 56 | — | 96 | 48 | 64 | Exhaustion → 2⁶⁴ |
| x % d | 0 | — | 48 | 0 | 8 | Exhaustion → 1 |
| 3⁴¹ | 56 | — | 88 | 48 | 64 | Exhaustion → 3⁴¹ |

The original 28 engine trials now all pass, including the controls. The
three wider inputs give six marked traps across twelve further trials.
These are three different operations and two failing margins per operation.
The private trial checks 37 cases because it excludes the three
multiplication controls. Both versions also pass 17,640 mixed calls against
BigInt, with 10,989 allocation checks for the production direct paths and
17,640 for the trial. The engine trial starts with dirty temporary memory and
checks the caller's bytes, free-list table and panic report.

### What follows for the target theorem

[Three independent replay implications](../bugs/repro/NatHeadroomReplay.lean)
end at `¬ Correct binaryModel scalarPrimitives`. Each takes just the
corresponding executable check as a premise. The proofs use the actual
`NoExhaustionWithinHeadroom` conjunct. They establish entry acceptance,
legality, the source result and budget, a related target start, and both
host laws. The host laws range over all well-formed requests of each
wrapper. A [cursor check and partial-page padding](../integration/talos/FirTalos/Binary/NatHost.lean)
make this possible. No public import is needed.

Each `#guard` evaluates compilation, typed export lookup, decoding and the
marked Talos trap on that exact input. The byte function used for replay
is proved equal to the model's full initialization, avoiding a 4 GiB Lean
array. Each check returns true. This is a counterexample by computation.
The closed Boolean equalities remain unproved in the kernel. The proofs of
the implications use only the standard axioms. The conclusion concerns
`Correct`, independently of the compiler coverage theorem.

## Direct-result implementation

[The emitter](../Fir/Wasm/Emit/ResidentNatArithmetic.lean) shares natural
limb loads, object construction and exact result conversion across the
arithmetic paths. Borrowed heap inputs remain unchanged.

* **Division and remainder.** For a multi-limb divisor and a positive
  bit-length difference below 32, or equal bit lengths, normalize the
  top bits and estimate the quotient from a 32-bit divisor. The estimate
  can overshoot by at most two. A base-2³² subtraction pass checks the
  final borrow and measures the remainder. Retry if necessary. A tagged
  answer uses no heap, a word-sized remainder uses wrapping subtraction,
  and a larger one is written directly into its exact fresh result.
  The [arithmetic proof](../Fir/Wasm/Concrete/NatShortDivision.lean)
  covers the guards for every immediate quotient on this branch. A small
  remainder alone does not bound the quotient. The mixed sweep includes
  42 pairs requiring two corrections.
* **Power.** After the zero and unit cases, try one word with a division
  outside the loop to detect overflow before multiplication. For a base
  with one set bit and a tagged exponent, compute the final limb and bit,
  clear the lower limbs and set the one result bit. The implementation
  checks all lower input limbs, including for heap bases. Other powers
  retain the general multiplication schedule.
* **Proof boundary.** [The placed call theorem](../integration/talos/FirTalos/Binary/NatPowerPlaced.lean)
  runs the actual decoded power helper for tagged inputs with result
  below 2⁶⁴. Its premises include the linked call site, a reached source
  reply and the current cursor bound. It accounts for exact-size reuse
  or a fresh result and preserves the store relation before the outer
  trace update. Full instruction proofs of multi-limb division and
  single-bit powers remain open.

A cold division returning 1 with a 64-limb divisor previously spent 544
bytes. Repeating the same width spent zero more, but switching to a new
width could still fail. The new short path spends zero on both. For 2¹⁰²⁴
cold growth fell from 656 to 168 bytes, equal to the result block. These
figures measure bytes. Runtime costs still need to be measured.

## Peak resources and the choice of workspace

[The source budget proofs](../Fir/Compiler/NatSourceBudget.lean) read the
charge from the real primitive reply and a state reached in a `SmallRun`.
The floor is 1,048,576 bytes. The bounds below describe the current
mathematical schedules. They do not grant any extra memory to the target.

| Operation | Proven bound | Consequence |
| --- | --- | --- |
| Wide division or remainder | At most 524,240 bytes of temporary limbs or 524,272 including the header, plus the result | The two distinct inputs must both fit the source heap. |
| General power, base ≥ 2, positive exponent, heap result | Exponent below 2²³, at most 45 products and 4,195,915 total bytes of fresh requests | This is cumulative growth if every reuse lookup misses. |
| Same power, one product step | At most twice the result charge plus 25 bytes, at most 2,097,177 bytes as objects or 2,097,081 as raw limbs | Only the accumulator, factor and new product need to coexist in this schedule. |

| Choice | Advantage | Cost or limitation |
| --- | --- | --- |
| Exact results in registers or final storage | No persistent reservation or scratch allocation | Applies only where width and dependencies allow it. |
| Scoped bytes above the cursor | [Opening and scrubbing](../Fir/Wasm/Concrete/NatWorkspace.lean) preserve the frontier and free lists. [Talos](../integration/talos/FirTalos/Binary/NatWorkspace.lean) restores the store relation. | Requires real extra room. The certified eight-byte remainder case needs 16 bytes even without a header. |
| Private slots below the report | Keeps temporary bytes outside the heap and works at all three tight margins | Adds 8 minimum pages for division or remainder and 32 for power. Needs a layout and lifetime proof. |
| General reuse changes | Could reduce repeated allocations | Cannot guarantee a first call with empty lists. Keep allocator work separate. |
| Increase the public budget | Makes a stated temporary margin available | Changes the theorem for every caller and still requires accounting for the cursor and lists. |

## Private trial and next decision

[The experiment](../bugs/repro/NatPrivateWorkspace.lean) selects storage
from the helper functions retained after pruning. With no surviving wide
operation the [planner](../Fir/Compiler/NatBankPlan.lean) returns the
original linked module. The control builds have two initial pages and a
heap beginning at byte 66,568.

| Wrapper | Temporary storage | Pages | Report start | Heap start | Encoded bytes, current → trial |
| --- | --- | ---: | ---: | ---: | ---: |
| `Nat.div` | One 512 KiB remainder | 10 | 525,320 | 590,864 | 6,867 → 7,324 |
| `Nat.mod` | One 512 KiB remainder | 10 | 525,320 | 590,864 | 7,076 → 7,527 |
| `Nat.pow` | Two 1 MiB products | 34 | 2,098,184 | 2,163,728 | 6,886 → 9,802 |

The free-list table ends at byte 1,024. The first slot starts at 1,032.
Power uses the selector at 1,024 and a second slot at 1,049,608.
A single active byte identifies the end of the region to both symbolic
and decoded report placement. Its value need not survive a call.

The first version used two 1 MiB slots even for division. The bound of
524,272 bytes leaves 16 bytes unused in a single 512 KiB slot. Only the
wide remainder buffer needs to go there. Ordinary answer allocations
remain in place. If the remainder itself is returned in the temporary
slot, the wrapper publishes an exact copy. Oversized requests can still
use the usual allocator and release path.

Power reads exponent bits from high to low, keeping the base borrowed
and alternating between the old and new product. Each use initializes
the selector. The final result is a tag or a fresh exact copy. A private
pointer must never escape through the result or a free list. Neither
operation rewinds the cursor. The test linker validates and encodes the
specialized symbolic module without patching any encoded bytes.

[Source bounds](../Fir/Compiler/NatBanks.lean) justify each multiplication
guard even if the product takes one fewer limb than the sum of input
lengths. The [Talos bit scan](../integration/talos/FirTalos/Binary/NatBankWalk.lean)
connects leading zeros, masks and shifts to that proof and to the final
allocation budget. [The store proof](../integration/talos/FirTalos/Binary/NatBankFrame.lean)
preserves `RoomStore` under writes confined to the region, including when
the region remains dirty. There is still a premise about the footprint of
the actual loop. Executing the three examples successfully does not
discharge that premise for every input.

### Shared layout and proof boundary

The first link discovers the retained rows. If any require storage, the
experiment reruns the same linker with a reserved prefix so the reset and
append instructions use the final report addresses. It checks row order,
marks the private extent, specializes the retained helpers, then validates
again. The [layout proof](../integration/talos/FirTalos/Binary/NatBankLayout.lean)
connects the plan to the decoded report and frames division writes in
either layout. This version requires empty static data.

[Selection checks](../bugs/repro/NatBankSelection.lean) exercise all eight
subsets of the three operations plus a shift that retains power indirectly.
The multiplication-only case compares encoded bytes against an ordinary
link. In the [mixed replay](../bugs/repro/nat-mixed-banks.mjs), four
calls share an instance. Each call computes two remainders and two powers.
The first power publishes a 48-byte result. Released blocks are reused,
so retaining a second public result brings total growth to 96 bytes.
The test poisons both slots before each call and checks that the live
result, borrowed inputs and panic report survive.

[Division](../integration/talos/FirTalos/Binary/NatDivisionWalk.lean)
proves the mathematical quotient and remainder for the high-to-low scan.
For the small-run domain both input widths are at most 8,388,352 bits.
The mathematical widths, shift and iteration count fit in 32 bits.
This leaves the machine calculation of those widths to prove and does
not extend to inputs outside the source budget.
[Power](../integration/talos/FirTalos/Binary/NatPowerLifetime.lean)
tracks the selector and live operand through the abstract product sequence.
A selector update followed by an in-slot eight-byte write leaves the old
operand untouched. This still requires the actual destination bounds.

**Recommendation.** Keep the layout experimental. Prove that the emitted
loops implement those scans, that each allocation and store stays within
its slot, that no nested call can reuse live storage, and that only the
exact result escapes. Check the same three tight inputs on production
output and measure the cost of the second link before enabling the layout.
