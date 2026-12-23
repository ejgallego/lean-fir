import Verso
import VersoManual
import VersoBlueprint
import FirBlueprint.Chapters.Counterexamples

open Verso.Genre Verso.Genre.Manual Informal

set_option verso.blueprint.autoDeps true

#doc (Manual) "Parallel Codex proof frontier" =>
%%%
tag := "unified-frontier"
%%%

This chapter defines the live, non-overlapping proof obligations leading to the
public FIR v2 compiler correctness theorem ({bpref "compiler-v2-refinement"}[]).
Each frontier node maps to one orthogonal work track with explicit upstream
dependencies so parallel Codex workers can discharge ready obligations cleanly
via `scripts/proof_swarm.py brief`.

# Track A: Executable typing and revised source semantics

:::definition "typed-impure-program-checker" (parent := "frontier") (owner := "semantics") (uses := "impure-type-classifier, lcnf-hygiene-check, decl-init-class, v2-parametric-runtime")
*Open obligation (Track A):* Define module-level `TypedImpureProgram arch program`
paired with a sound executable checker run across all 439 validation corpus
entries, enforcing finite `ImpureType.ofExpr?` typing, non-recursive lexical
`jp`, saturated `.fap`, boxed-ABI `.pap`, non-empty `.fvar`, normalized `cases`,
heap-only `isShared`, and `ObjectLayoutLimits.leanC`.
:::

:::theorem "v2-source-preservation" (parent := "frontier") (owner := "semantics") (uses := "typed-impure-program-checker, v2-ghost-open-slot-heapwf, v2-sticky-rc-semantics, v2-source-meter-oracle")
*Open obligation (Track A):* Prove `HeapWF` preservation (ghost open-slot set
`O`, owned/borrowed root conservation, acyclicity, and local boxed-ABI closure
invariants) across revised Final Impure LCNF execution steps and admissible leaf
external oracles.
:::

# Track B: Pure Wasm32 migration (retiring `wasm32-lean64`)

:::definition "wasm32-layout-without-promoted-tag" (parent := "frontier") (owner := "wasm32") (uses := "word-size-arch, scalar-boxing-policy, object-layout-limits, wasm-total-lower")
*Open obligation (Track B):* Migrate `Fir/Wasm/Concrete/` and `Fir/Wasm/Emit/`
from the `wasm32-lean64` hybrid to Pure Wasm32 (`arch = .bits32`): 32-bit
`USize`, heap-boxed `UInt32`, `maxTaggedPayload = 2^31 - 1`, and complete
deletion of `PromotedTag` and 4-byte pointer-slot padding.
:::

:::theorem "wasm32-sticky-rc-runtime" (parent := "frontier") (owner := "wasm32") (uses := "v2-sticky-rc-semantics, wasm32-layout-without-promoted-tag")
*Open obligation (Track B):* Update Wasm32 resident and host RC helpers to freeze
at `INT_MAX = 2^31 - 1` matching `ObjectLayoutLimits.leanC`, and prove
refinement of `inc`/`dec`/`isShared`/`reset`/`reuse`/`del` with zero RC-overflow
exhaustion.
:::

:::theorem "wasm32-lower-correctness" (parent := "frontier") (owner := "wasm32") (uses := "wasm32-layout-without-promoted-tag, wasm-validator-laws, wasm-private-validator-laws")
*Open obligation (Track B):* Prove lowering soundness and symbolic validation
acceptance for `TypedImpureProgram .bits32` using total `Fir.Wasm.Lower` (zero
`partial def`s) and `ValidateLaws` without brittle `cbv` blowups.
:::

# Track C: Vertical slice and Tier 1 unified refinement

:::theorem "bits32-vertical-slice" (parent := "frontier") (owner := "wasm32") (tags := "program-instance, retain-control") (uses := "artifact-refines, no-exhaustion-within-headroom, forward-oracle-to-backward, v2-source-preservation, wasm32-sticky-rc-runtime, wasm32-lower-correctness, structured-wasm-call-steps")
*Open obligation (Track C — first end-to-end milestone):* Instantiate
`ArtifactRefines` and `NoExhaustionWithinHeadroom` on one real compiled
`bits32` entry through `Lcnf.compileEntry` exercising all five behaviors through
the exact same relation: normal return, silent loop, repeated visible I/O calls,
external refusal, and one reached heap capacity limit (`ValidCut` tied to the
actual failing target step).
:::

:::theorem "control-reuse-preserved-scalar" (parent := "frontier") (owner := "wasm32") (tags := "program-instance, retain-control") (uses := "bits32-vertical-slice")
*Open control (Track C):* End-to-end differential and proof control for
`ExpandResetReuse` preserving an unchanged scalar/usize field while modifying
another (and omitting self-`oset` on unchanged object fields), verified against
`lcnf-c-wasm` on both exclusive and shared paths.
:::

:::theorem "tier1-core-refinement" (parent := "frontier") (owner := "wasm32") (uses := "bits32-vertical-slice")
*Open obligation (Track C):* Generalize the vertical slice to all Tier 1
programs: mixed scalars, constructors/projections, `cases`, lexical `jp`/`jmp`,
recursion with silent and reactive divergence, sticky RC, `reset`/`reuse`, and
public I/O plus private `Nat`/`Array` primitives.
:::

:::theorem "tier1-coverage" (parent := "frontier") (owner := "wasm32") (uses := "typed-impure-program-checker, wasm32-lower-correctness, target-backend")
*Open obligation (Track C):* Separate concrete backend coverage theorem proving
every Wasm32-supported `TypedImpureProgram .bits32` compiles via
`Lcnf.compileEntry` into a `CompiledArtifact` with fixed export and ABI.
:::

# Track D: Tier 2 closures and Tier 3 binary & resident linking

:::theorem "tier2-boxed-closure-refinement" (parent := "frontier") (owner := "wasm32") (uses := "tier1-core-refinement")
*Open obligation (Track D):* Extend `tier1-core-refinement` to `.pap` and
`.fvar` under-, exact-, and over-application using CakeML `closLang`-style local
boxed-ABI `HeapWF` invariants (keeping static dispatch tables purely inside
Wasm32 lowering).
:::

:::theorem "tier3-wasm-host-elimination" (parent := "frontier") (owner := "wasm32") (uses := "tier2-boxed-closure-refinement, resident-link-facts")
*Open obligation (Track D):* Prove Wasm-level resident host-import elimination
for private runtime primitives over arbitrary valid Talos Wasm modules,
including shared heap/global framing for re-entrant helpers (`lean_apply_n`,
recursive `lean_dec`), `elem` table remapping, and eliminating remaining
`partial def`s in `Fir/Wasm/Emit/Resident*.lean`.
:::

:::theorem "tier3-binary-end-to-end" (parent := "frontier") (owner := "wasm32") (uses := "tier3-wasm-host-elimination, wasm-binary-roundtrip, wasm-binary-transport")
*Open obligation (Track D):* Compose resident linking, `Binary/RoundTrip`,
`ClosedBinary`, and `Binary/Transport` to transport `ArtifactRefines` and
`NoExhaustionWithinHeadroom` all the way to emitted/decoded zero-import Wasm32
bytes (for private-primitive programs or explicit visible I/O channels).
:::

# Track E: Future 64-bit native ISA backends (`arm64` and `x86_64`)

:::theorem "native64-arm64-x86-64-backend" (parent := "frontier") (owner := "native64") (uses := "v2-source-preservation, artifact-refines, no-exhaustion-within-headroom, forward-oracle-to-backward, target-backend")
*Future track (Track E):* Instantiate `TargetBackend .bits64` against formal
Lean 4 `arm64` (Sail / LNSym) and `x86_64` (Sail) semantics via a shared native
CFG/RTL mid-end and `lean.h` runtime primitive contracts—reusing `Arch.lean`,
`Target.lean`, `TypedImpureProgram .bits64`, and FRO's upstream proof without
modifying the source semantics or top-level theorem.
:::

# Top-level FIR v2 public theorem

:::theorem "compiler-v2-refinement" (parent := "frontier") (owner := "root") (uses := "artifact-refines, no-exhaustion-within-headroom, behavior-refines-trans, target-backend")
For every concrete compiled artifact returned by FIR's pipeline for a
`TypedImpureProgram` (`arch = .bits32` for Wasm32; `arch = .bits64` for future
native targets) and every pair of related admissible deterministic external
oracles, the compiled artifact satisfies `ArtifactRefines` (covering normal
returns, defined failures, silent and reactive divergence, `goesWrong` prefixes,
and run-evidenced resource exhaustion) together with `NoExhaustionWithinHeadroom`
on metered runs.
:::

:::proof "compiler-v2-refinement" (uses := "v2-source-preservation, wasm32-sticky-rc-runtime, wasm32-lower-correctness, bits32-vertical-slice, tier1-core-refinement, tier1-coverage, tier2-boxed-closure-refinement, tier3-wasm-host-elimination, tier3-binary-end-to-end")
Assemble Track A (source semantics and `HeapWF` preservation), Track B (Pure
Wasm32 layout, sticky RC, and total lowering), Track C (vertical slice, Tier 1
core refinement, and concrete coverage), and Track D (Tier 2 boxed closures and
Tier 3 Wasm-level host elimination + binary round-trip/transport), composing
passes via `Behavior.Refines.trans`.
:::
