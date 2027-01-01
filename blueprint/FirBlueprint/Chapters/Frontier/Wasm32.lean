import Verso
import VersoManual
import VersoBlueprint
import FirBlueprint.Chapters.Frontier.Semantics

open Verso.Genre Verso.Genre.Manual Informal
open Verso.Genre.Manual.InlineLean

set_option verso.blueprint.autoDeps true

#doc (Manual) "Track B: Pure Wasm32 migration (retiring `wasm32-lean64`)" =>

:::definition "wasm32-layout-without-promoted-tag" (parent := "frontier") (owner := "wasm32") (lean := "Fir.Wasm.Concrete.encodeTagged, Fir.Wasm.Concrete.allocateNatural, Fir.Wasm.Concrete.boxScalar, Fir.Wasm.Concrete.allocateConstructor")
Wasm32 uses four-byte object slots, a 32-byte runtime header and an i32
`USize`. Immediate naturals and nullary tags fit in 31 bits. Larger
naturals use counted limb arrays. `UInt32` always uses a heap box, and
small signed integers range from −2³⁰ through 2³⁰−1. The allocator rejects
oversized nullary tags. Legacy readers can still recognize old markers.
:::

:::theorem "wasm32-sticky-rc-runtime" (parent := "frontier") (owner := "wasm32") (lean := "Fir.Wasm.Bits32.RcWordRefines, Fir.Wasm.Bits32.incWord_refines, Fir.Wasm.Bits32.decWord_refines, Fir.Wasm.Bits32.frozen_absorbing, Fir.Wasm.Concrete.incrementReference_freezes, Fir.Wasm.Concrete.decrementReferenceOnce_frozen, FirTalos.Concrete.ResidentRelease.wp_liveReleaseProgram_frozen, FirTalos.Concrete.ResidentRelease.wp_decrementOnceProgram_frozen")
Sticky-frozen 32-bit header RC (`m_rc > 2^31 - 1`, canonical `0x80000000`,
leaving `flags` untouched) proved across `Fir.Wasm.Bits32.StickyRC`,
`Fir.Wasm.Concrete` (`incrementReference_freezes`, `decrementReferenceOnce_frozen`),
all four resident decrement sites plus `ResidentReferenceCount`, and `FirTalos`
(`wp_liveReleaseProgram_frozen`, `wp_decrementOnceProgram_frozen`).
:::

:::theorem "wasm32-lower-correctness" (parent := "frontier") (owner := "wasm32") (uses := "wasm32-layout-without-promoted-tag, wasm-validator-laws, wasm-private-validator-laws, v2-general-coverage")
*Largely discharged (Track B).* {bpref "v2-general-coverage"}[]
(`Fir.Compiler.GeneralCoverage`) proves total lowering, symbolic validation,
and direct self-tail elimination (`lower_ok_of_supported`,
`validateModule_ok_of_lower`, `lowerWithTailCalls_ok_of_accepted`, including
generated `apply_n` dispatchers) under explicit admission side-conditions
(`NoErasedCachedCalls`, `DirectErasedJumpsProgram`, `NoApplyNameCollision`),
leaving only resolution of those admission boundaries
({bpref "probe-general-coverage-admissions"}[]).
:::

:::theorem "v2-general-coverage" (parent := "frontier") (owner := "wasm32") (lean := "Fir.Compiler.GeneralCoverage.lower_ok_of_supported, Fir.Compiler.GeneralCoverage.validateModule_ok_of_lower, Fir.Compiler.GeneralCoverage.lowerWithTailCalls_ok_of_supported, Fir.Compiler.GeneralCoverage.lowerWithTailCalls_ok_of_accepted")
*Stage 1 of `Covers` (`GeneralCoverage`):* Proves that every supported
(and every accepted, under `NoErasedCachedCalls`, `DirectErasedJumpsProgram`,
and `NoApplyNameCollision`) Final Impure LCNF module lowers cleanly through
`Fir.Wasm.lower` (including generated `apply_n` dispatchers), passes
`validateModule`, and succeeds through `lowerWithTailCalls` without `cbv`
unfolding. The necessity of the three admission guards is witnessed in
{bpref "probe-general-coverage-admissions"}[].
:::

:::theorem "v2-routed-coverage" (parent := "frontier") (owner := "wasm32") (lean := "Fir.Compiler.RoutedCoverage.validateModule_of_route, Fir.Compiler.RoutedCoverage.route_ok_of_lowerWithTailCalls, Fir.Compiler.RoutedCoverage.routed_ok_of_supported, Fir.Compiler.RoutedCoverage.routed_ok_of_accepted, Fir.Compiler.RoutedCoverage.routed_entry_export_ready_of_accepted")
*Stage 2 of `Covers` (`RoutedCoverage`):* Proves that `CachedExport.route`
succeeds on every lowered/tail-eliminated module from Stage 1, preserves
symbolic `validateModule` and closure/initializer metadata, and leaves every
requested accepted entry export-ready (`routed_entry_export_ready_of_accepted`).
:::

:::theorem "v2-encode-coverage" (parent := "frontier") (owner := "wasm32") (lean := "Fir.Compiler.EncodeCoverage.encode_ok_of_validateModule, Fir.Compiler.EncodeCoverage.encode_ok_of_validated_closed, Fir.Compiler.EncodeCoverage.prepare_preserves_validateModule, Fir.Compiler.EncodeCoverage.routed_then_prepared_ok_of_accepted, Fir.Compiler.EncodeCoverage.prepared_then_routed_ok_of_accepted, Fir.Compiler.EncodeCoverage.compileBinaryArtifact_of_linked_valid")
*Stage 3 of `Covers` (`EncodeCoverage`):* Proves `BinaryNames.prepare`
preserves symbolic validation and cache guards in either order with export
routing (`routed_then_prepared_ok_of_accepted`,
`prepared_then_routed_ok_of_accepted`), proves `Fir.Wasm.Emit.encode` succeeds
on every validated closed module (`encode_ok_of_validated_closed`), and reduces
`compileBinaryArtifact` coverage directly to Stage 4 resident linking validity
(`compileBinaryArtifact_of_linked_valid`).
:::

# Mixed heaps and captured arguments

:::theorem "v2-heap-representation" (parent := "frontier") (owner := "wasm32") (lean := "Fir.Wasm.Concrete.SpecHeap.HeapRel.pack, Fir.Wasm.Concrete.SpecHeap.HeapRel.represents, Fir.Wasm.Concrete.SpecHeap.represents_module, Fir.Wasm.Concrete.SpecHeap.HeapRel.roomy_start")
An owned, closed heap with known layouts and at most one MiB of charged
storage has a concrete image. Packing bounds the cursor by the reserved
prefix plus the source charge. For a legal input on a small run this gives
a related start within the heap budget. The call stack and report buffer
still need their own bounds.
:::

:::theorem "v2-mixed-heap-steps" (parent := "frontier") (owner := "wasm32") (lean := "Fir.Wasm.Concrete.SpecHeap.HeapRel.inc, Fir.Wasm.Concrete.SpecHeap.HeapRel.dec, Fir.Wasm.Concrete.SpecHeap.HeapRel.read_string, Fir.Wasm.Concrete.SpecHeap.HeapRel.read_integer, Fir.Wasm.Concrete.SpecHeap.HeapRel.read_natural, Fir.Wasm.Concrete.SpecHeap.HeapRel.unbox, Fir.Wasm.Concrete.SpecHeap.HeapRel.oproj")
The same heap relation supports reads of strings, integers, naturals,
boxed scalars and constructor fields. Reference counting follows owned
fields in source order, including closure captures. A frozen count stays
frozen. These facts concern concrete operations on related cells.
:::

:::theorem "v2-heap-allocation" (parent := "frontier") (owner := "wasm32") (lean := "Fir.Wasm.Concrete.SpecHeap.Payload.progress, Fir.Wasm.Concrete.SpecHeap.Payload.cut_iff, Fir.Wasm.Concrete.SpecHeap.Payload.run_of_small, Fir.Wasm.Concrete.SpecHeap.HeapRel.ctor_of_charge")
A payload allocation succeeds, reaches a local heap cut, or overflows a
header field. The cut records the actual operation and remaining space.
For a charged allocation within the small-run bound the cursor has room.
The machine must still reach the allocation and classify the trap.
:::

:::theorem "v2-runtime-index" (parent := "frontier") (owner := "wasm32") (lean := "Fir.Compiler.Coverage.collectRuntimeOps_indexed, Fir.Compiler.Coverage.lowerWithTailCalls_indexed, Fir.Compiler.Coverage.lowerWithTailCalls_closure_tables, Fir.Compiler.Coverage.validateModule_of_lowerWithTailCalls_success")
Every runtime call in a fragment of a lowered function occurs in the
module's ordered table, including calls inside loops and either branch.
The self-tail-call pass preserves that table and the closure metadata.
Successful checked lowering gives a validated output. Proving success for
every supported input remains part of coverage.
:::

:::theorem "v2-closure-transfer" (parent := "frontier") (owner := "wasm32") (lean := "Fir.Wasm.Concrete.SpecHeap.ReadsLocals.arguments, Fir.Wasm.Concrete.SpecHeap.compiled_capture_operands, Fir.Wasm.Concrete.SpecHeap.HeapRel.step_pap, Fir.Wasm.Concrete.SpecHeap.HeapRel.step_apply")
For a partial application in a lowered body, related live locals supply
the captured words in the exact order of the emitted loads. The
{bpref "v2-runtime-index"}[operation table] supplies the descriptor lookup.
Allocation preserves the mixed heap relation under explicit bounds on
table size and heap use. For an application step, the concrete snapshot
transfers the captures before the source either allocates another closure
or calls the function, saving excess arguments in a frame. Execution of
the full generated dispatch sequence is still open.
:::
