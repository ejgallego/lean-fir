import Verso
import VersoManual
import VersoBlueprint
import FirBlueprint.Chapters.Frontier.Linking

open Verso.Genre Verso.Genre.Manual Informal
open Verso.Genre.Manual.InlineLean

set_option verso.blueprint.autoDeps true

#doc (Manual) "Open proof-strategy obligations (live five-count frontier)" =>

The {ref "high-level-overview"}[overview] lists what is open, computed from Lean.
The nodes below describe that work. Each has the tag of its strategy count in
`docs/proof-strategy.md`, and `python3 scripts/proof_swarm.py counts` fails if
these nodes and Lean disagree about what is open. The first two are questions
about the scope of the statement. They are not premises of the final theorem, so
they have no count.

:::theorem "open-part1-unrefined-lowering" (parent := "frontier") (owner := "semantics") (uses := "tier1-core-refinement")
*Scope of the statement, domain widening:* `Unrefined` is currently inside
`Accepted`. Removing it broadens `Accepted`
by repairing erased-parameter lowering, replaying the same domain, and adding a
positive regression for erased references.
:::

:::theorem "open-part1-public-report-boundary" (parent := "frontier") (owner := "semantics") (uses := "tier1-core-refinement")
*Scope of the statement, public reports:* Resolve or scope the
public-report observer collision (`FIR-BUG-wasm-none-public-report-collision`)
for any public-I/O consumer path by carrying the observation from the reply.
:::

:::theorem "open-part2-warm-unchanged" (parent := "frontier") (owner := "wasm32") (tags := "count-2-passes") (lean := "FirTalos.Linking.warmUnchanged") (uses := "v2-joint-table-contract, v2-runtime-decrement-adapt")
*Part 2 pass refinement (`count-2-passes`, closed for Theorem B):* By maintainer
decision, `ResidentRelease.droppableKinds` was made empty for the proof of
{bpref "v2-table-correct"}[], so `specializeCheckedDecrementFunction` leaves every function unchanged
and `FirTalos.Linking.warmUnchanged` discharges `Gaps.unchanged`
unconditionally for every binary artifact. Re-enabling the `tagged`-local
decrement optimization later requires its semantic refinement proof.
:::

:::theorem "open-part3-helper-int-of-nat" (parent := "frontier") (owner := "wasm32") (tags := "count-3-helpers") (lean := "FirTalos.Linking.Joint.IntOfNat.entry") (uses := "v2-signature-gaps")
*Part 3 helper family (`count-3-helpers`, closed):*
`FirTalos.Linking.Joint.IntOfNat.entry` proves unconditional `All.entry`
membership of `Int.ofNat` at Lean's owned signature (`(x : tobject) → tobject`,
`borrow = false`) across immediate, one-limb, and multi-limb `Nat` operands
with free-list reuse, bump allocation, and marked OOM in both observing and
bounded runs.
:::

:::theorem "open-part3-helper-wide-nat-div-mod-pow" (parent := "frontier") (owner := "wasm32") (tags := "count-3-helpers") (lean := "FirTalos.Linking.Joint.NatPow.entry") (uses := "v2-joint-table-contract")
*Part 3 helper family (`count-3-helpers`, closed):*
`FirTalos.Linking.Joint.NatPow.entry` proves `All.entry` membership of
arbitrary-precision `Nat.pow`. The general case squares and multiplies in place
in a single buffer with no temporary allocation on the public heap. A result
that is too large for the address space ends in marked OOM before any allocation.
With `Nat.div` and `Nat.mod` ({bpref "open-part3-helper-nat-div-mod"}[]) this
closes the wide arithmetic helpers.
:::

:::theorem "open-part3-helper-nat-div-mod" (parent := "frontier") (owner := "wasm32") (tags := "count-3-helpers") (lean := "FirTalos.Linking.Joint.NatDiv.entry, FirTalos.Linking.Joint.NatMod.entry") (uses := "v2-joint-table-contract")
*Part 3 helper family (`count-3-helpers`, closed):*
`FirTalos.Linking.Joint.NatDiv.entry` and `FirTalos.Linking.Joint.NatMod.entry`
prove `All.entry` membership of arbitrary-precision `Nat.div` and `Nat.mod`.
The wide case scans the digits of the dividend in place, restores them, and
allocates only the result, so it needs no workspace charge. Single-limb divisors
and short quotients have their own loops, and all three cases share one proof of
allocation and exhaustion.
:::

:::theorem "open-part3-helper-int-mul" (parent := "frontier") (owner := "wasm32") (tags := "count-3-helpers") (lean := "FirTalos.Linking.Joint.IntMul.entry") (uses := "v2-joint-table-contract")
*Part 3 helper family (`count-3-helpers`, closed):*
`ResidentNatMultiplication.integerFunction` multiplies signed integers directly
(word-product fast path + Comba wide path with zero boxed `Nat` intermediates,
resolving the `Int.mul (-2^30) 1` transient frontier bump), and
`FirTalos.Linking.Joint.IntMul.entry` proves unconditional `All.entry`
membership across immediate, 1-limb, and multi-limb `Int` operands with
free-list reuse, bump allocation, and marked OOM in both observing and bounded
runs.
:::

:::theorem "open-part3-helper-float-and-nat-staged" (parent := "frontier") (owner := "wasm32") (tags := "count-3-helpers") (lean := "FirTalos.Linking.Joint.NatShiftLeft.entry") (uses := "v2-joint-table-contract")
*Part 3 helper families (`count-3-helpers`, closed):*
`ResidentNatArithmetic.shiftLeftFunction` shifts directly into a single
exact-size allocation without materializing `2^right`, and
`FirTalos.Linking.Joint.NatShiftLeft.entry` integrates arbitrary-precision
`Nat.shiftLeft` unconditionally into `All.entry` across zero, immediate,
1-limb, multi-limb, and `≥ 2^35` overflow-cap OOM cases (completing all staged
helper families alongside all 16/16 IEEE-754 `Float` ops, Comba `Nat.mul`,
`Nat.{log2, land, lor, shiftRight}`, `String.Pos.Raw.{next, prev, extract}`,
and `USize.repr`).
:::

:::theorem "open-part3-helper-container-writes" (parent := "frontier") (owner := "wasm32") (tags := "count-3-helpers") (uses := "v2-joint-table-contract")
*Part 3 helper families (`count-3-helpers`):* Wire the remaining `Array`,
`String` and `ByteArray` helpers into `All.entry`, then any other open helper in
the order that the sweep of real programs gives. The
{ref "high-level-overview"}[overview] lists the open ones, computed from Lean.
:::

:::theorem "open-part3-bridge-to-correct" (parent := "frontier") (owner := "wasm32") (tags := "count-3-hypotheses") (lean := "FirTalos.Linking.Joint.meetsContract_of_gaps, FirTalos.Linking.Joint.correct_of_gaps") (uses := "v2-joint-table-contract, v2-binary-target-model")
*Part 3 top-level bridge (`count-3-hypotheses`, closed):*
`Joint.meetsContract_of_gaps` and `Joint.correct_of_gaps` bridge
`Joint.tableContract` directly to `Correct binaryModel callPrimitives` across
arbitrary related hosts. With `FitsHeadroom` keyed to the source host, the
memory certificate no longer depends on the target host and `Gaps.certificate`
is eliminated.
:::

:::theorem "open-part3-imports-covered" (parent := "frontier") (owner := "wasm32") (tags := "count-3-hypotheses") (lean := "FirTalos.Linking.CheckedRuntime.allowed_of_lower, FirTalos.Linking.Joint.runtimeImport_covered, FirTalos.Linking.Joint.importsCovered_iff") (uses := "v2-joint-table-contract")
*Part 3 import coverage and unreachable calls are discharged (`count-3-hypotheses`, closed).*
For every accepted program that compiles, `Joint.runtimeImport_covered`
classifies every runtime row as a core operation, a cache write or a closure
operation without any `Supported` premise. Unreachable external calls outside
`SourceFailure.Reaches` and unselected dead imports (including flat-named dead
imports) are screened in `FirTalos.Binary.Outside`, so `Gaps.outside` and
`InScope.names` are eliminated and `Joint.meetsContract_of_gaps` needs only
reachable external coverage (`Gaps.externals`).
:::

:::theorem "open-part3-public-io-and-privacy" (parent := "frontier") (owner := "wasm32") (tags := "count-3-hypotheses") (uses := "v2-joint-table-contract")
*Part 3 external coverage & public I/O (`count-3-hypotheses`,
`Gaps.externals`):* `Joint.private_of_publicImported` derives
`PrivatePrimitives` from `PublicImported` and `SelfContained` for every
compiled binary artifact. `Gaps.externals` requires only table entries for the
external declarations reachable from the entry or a constant
(`SourceFailure.Reaches (All.entry.scope m) m entry`), with no coverage or
naming condition on unreachable calls or unselected imports. For reached
`panicCore` calls (including name-independent panic aliases),
`Joint.application_refines` now derives hosted trap replay from source
`.unreach` or earlier exhaustion via `HostedFailure.hosted_unreach` (other
wrong-shape faults remain excluded per
`bugs/FIR-BUG-contract-report-before-wrong-shape.md`),
`PanicCoreService.observing_operations` (`PanicCoreOperation`) supplies
guarded observing-mode reporting rows for both closure modes, and
`PanicCoreService.binary_unreachable_of_reports` (`PanicCoreReplay`) consumes
them to establish `MatchesWrongPrefix` on the actual binary. Remaining steps
for `tableCorrect` inclusion: proving the `ReportArgs` guard on reached calls,
bounded-mode report accounting, and wiring into `tableCorrect`. Also open: a
table entry for every external that an accepted program can enter (the
`count-3-helpers` nodes), and the host relation for public I/O imports beyond
self-contained binaries.
:::

:::theorem "open-covers-stage4-link" (parent := "frontier") (owner := "wasm32") (tags := "count-covers") (lean := "FirTalos.Binary.MainTheorem.covers_typedBinaryBackend, FirTalos.Binary.MainTheorem.honesty_typedBinaryBackend, FirTalos.Binary.MainTheorem.binaryBytes_iff, FirTalos.Binary.MainTheorem.firstFailure_iff") (uses := "v2-encode-coverage, v2-link-coverage-partial, v2-link-coverage-general")
*Coverage Stage 4 (`count-covers`, closed):*
`MainTheorem.covers_typedBinaryBackend` proves `Covers typedBinaryBackend` with
no premise. Every accepted and supported program, with any of the external
primitives that the linker implements, compiles to a binary that exports the
requested entry, or is refused with a typed size error.
`MainTheorem.honesty_typedBinaryBackend` proves that these refusals are honest:
an early refusal names a limit that the source program exceeds, and a refusal
for the size of the binary reports the exact number of encoded bytes
(`binaryBytes_iff`). An early refusal also identifies the first installer that
fails in the link plan (`firstFailure_iff`).
:::
