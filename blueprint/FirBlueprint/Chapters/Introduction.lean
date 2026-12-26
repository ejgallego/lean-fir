import Verso
import VersoManual
import VersoBlueprint
import FirBlueprint.Chapters.Metadata

open Verso.Genre Verso.Genre.Manual Informal

#doc (Manual) "Guarantees, architecture and parallel proof roadmap" =>
%%%
tag := "compiler-argument"
%%%

FIR verifies the back-end compiler from captured
{bpref "lcnf_phase_program"}[Final Impure Lean Compiler Normal Form (LCNF)] to
executable target code. Upstream compilation from Lean source to Final Impure
LCNF is owned by FRO colleagues; FIR owns the shared word-size-parametric
impure semantics, behavioral refinement contract, and concrete backend proofs.

# Current verification status (synced at `9ac8611ab`)

This Blueprint reports compiled Lean theorems directly and separates what is
kernel-proved today from what remains open toward {bpref "compiler-v2-refinement"}[].

## What is kernel-proved today

* *Target-independent source semantics & contract (`Fir/LeanIR/Spec/`, `Fir/Compiler/`):*
  `WordSize`-parametric Final Impure LCNF operational semantics
  ({bpref "v2-parametric-runtime"}[], {bpref "v2-parametric-step"}[]),
  sound executable module typing ({bpref "typed-impure-program-checker"}[],
  443/443 corpus entries), Tier 1 ownership preservation
  ({bpref "v2-source-preservation"}[]), CompCert/CakeML 5+1 behavioral
  refinement ({bpref "behavior-refines-trans"}[], {bpref "artifact-refines"}[],
  {bpref "forward-oracle-to-backward"}[]), the top-level contract
  ({bpref "v2-compiler-goals"}[]: `CompilerV2Goal`, `Correct`, `Covers`,
  `SelfContained`, `BytesOnlyRuns` with `T.slots a = T.slots b`, `Interprets`),
  and Lean's leaf-primitive table ({bpref "v2-leaf-primitive-table"}[]:
  `scalarPrimitives`, `leafTable`) with its Wasm32 host
  ({bpref "v2-leaf-primitive-host"}[]).
* *Tier 1 unified hosted Wasm32 contract ({bpref "v2-hosted-unified-contract"}[]):*
  `FirTalos.HostedSteps.compiled_meetsContract_of_noInternalGround` proves
  all three clauses of `MeetsContract` for *100% of `Accepted` compiled exports*
  of `FirTalos.hostedBackend`—`.regular`, `.closedLazy` (slotted and unslotted,
  warm and cold), and `.simpleGround`; both valued and `.void` return types;
  with or without direct self-tail rewrites; across both `Hosting` modes
  (`.frontier` and `.lists guard`). Its sole side-condition beyond
  `Contract.Correct` is `noGround`, which is provably irreducible under current
  `Accepted` (witnessed by `bugs/FIR-BUG-wasm-none-ground-repeat-io.md`).
* *Tier 3 decoded-Wasm binary model ({bpref "v2-binary-target-model"}[]):*
  `FirTalos.Binary.BinaryModel.binaryModel : TargetModel typedBinaryBackend`
  decodes and executes `.wasm` bytes directly (`compileBinaryArtifact_decodes`),
  supports D1 Option B warm cache-slot installation and pruned-slot readback
  (closing both `FIR-BUG-wasm-none-binary-model-warm-cache` and
  `FIR-BUG-wasm-none-warm-cache-returned-list`), and proves
  `BytesOnlyRuns binaryModel` (`bytesOnly_binaryRuns`, for equal bytes and
  equal `T.slots`) and `SelfContained binaryModel` (`binary_selfContained`).
* *Tier 3 warm/cold constants across all three entry classes ({bpref "v2-binary-routed-constants"}[], {bpref "v2-binary-core-placed"}[], {bpref "v2-core-helpers-ship"}[]):*
  `initializers = #[]` is now *lifted*. `compiled_core_ships` proves all 15
  proved core resident helper families ship unchanged in `art.linked.functions`.
  `binaryMeetsContract_constants_compiled` proves full 3-clause
  `MeetsContract binaryModel` across `.regular`, `.closedLazy`, and
  `.simpleGround` entries (valued and `.void`) with cold and caller-supplied
  warm object, scalar, and pruned constants (discharging `MarkerShips`,
  `floating` floor, warm `HostedStoreRel`, routed layout, and the
  2-global-per-initializer emitter). `HostedSteps.validated_route_of_binary`
  proves routing success and symbolic validation directly from
  `compileBinaryArtifact`, and `binaryMeetsContract_constants_or_targetError`
  eliminates the hosted compilation hypothesis down to a single Talos
  `.targetValidation` branch. For cache-free modules,
  `binaryMeetsContract_regular_or_ground_placed` covers regular and ground
  entries with arbitrary oracles, and `binary_regular_placed_front` drops
  `unchanged` checked-`.dec` down to 3 front-adaptation/tagged premises.
* *Tier 3 parametric private word/scalar externals ({bpref "v2-binary-external-words"}[], {bpref "v2-binary-live-external-guard"}[]):*
  `binaryMeetsContract_constants_words`, `binaryMeetsContract_words_of_imports`,
  `binaryMeetsContract_words_of_bounds`, and `binaryMeetsContract_constants_words_via`
  (plus cache-free `binaryMeetsContract_regular_or_ground_with_externals`) mix
  core runtime operations, cold/warm constants, and private word/scalar
  externals with narrow `UInt8`/`UInt16` argument range guards and live source
  argument recovery (`live_of_return`).
* *Strict closure guard ({bpref "probe-closure-matches-obstructions"}[]):*
  Closure tests now require live source closures (`d5671a6c3`,
  `hostedStoreRel_closureMatches_unjustified_mismatch_rejected`), and closure
  projections read the in-progress closure application.

## What remains open toward full `CompilerV2Goal`

1. *Talos target validation (`HostedValidate`):* Close the `.targetValidation`
   branch in `binaryMeetsContract_constants_or_targetError`
   (`artifacts_of_binary_or_targetError`) so hosted adaptation follows from
   symbolic validation unconditionally.
2. *Checked-decrement specialization (`RuntimeDecrementAdapt` + void `RuntimeDecrementBridge`):*
   Discharge the 3 front-adaptation/tagged premises and void bridge from
   `binary_regular_placed_front` to eliminate `unchanged` checked-`.dec`
   completely.
3. *Concrete resident external helper placement & `Nat`/`Int` canonicality:*
   Supply concrete `HelperFacts` and `Installs` into
   `binaryMeetsContract_constants_words` / `binaryMeetsContract_constants_words_via`
   for fixed-width / `USize` (`LinkerFixedWidth`), `Nat`/`Int` decisions (once
   the mirror/operand canonicality gap closes), `String`, and `Array` helpers.
4. *Linked closures and destructive `reset`/`reuse`:* Close the remaining
   closure stale-globals invariant (`hostedStoreRel_closureMatches_dirtyGlobal_traps`)
   and D6 exclusive closure recycling mismatch
   (`FIR-BUG-wasm-none-closure-application-recycle-mismatch`), prove
   `closureProj` and `closureApply` end-to-end, and link `reset`/`reuse`
   (noting that `.usizeProj` and `.usizeSet` have no resident emitter yet).
5. *General compilation coverage (`Covers`) and boundary decisions:* Prove
   total `compileBinaryArtifact` coverage on `Supported` modules (up to
   `maxBinaryBytes = 256 MiB`) and resolve the `noGround`
   (`FIR-BUG-wasm-none-ground-repeat-io`) and public-report observer
   (`FIR-BUG-wasm-none-public-report-collision`) boundaries.

# Multi-target architecture: Pure Wasm32 now, arm64 and x86-64 next

Because 32-bit WebAssembly linear memory is insufficient for full Lean, FIR v2
strictly separates target-independent verification infrastructure from
Wasm32-specific lowering:

:::table +header
*
  * Layer
  * Word size
  * Owned definitions and theorems
*
  * *Target-independent core* (`Fir/LeanIR/`, `Fir/Compiler/`)
  * Parametric `arch : WordSize` (`bits32` | `bits64`)
  * {bpref "word-size-arch"}[], {bpref "object-layout-limits"}[], {bpref "impure-type-classifier"}[], revised Final Impure LCNF operational semantics, {bpref "source-fuel-accounting"}[], {bpref "source-meter"}[], {bpref "compiler-behavior"}[], {bpref "behavior-refines-trans"}[], {bpref "artifact-refines"}[], and {bpref "forward-oracle-to-backward"}[].
*
  * *First full backend: Pure Wasm32* (`Fir/Wasm/`, `FirTalos/`)
  * `arch = .bits32`
  * Retires the `wasm32-lean64` hybrid (deleting `PromotedTag`), declines Wasm64 `memory64`, and instantiates {bpref "target-backend"}[] against Talos Wasm32, {bpref "wasm-binary-roundtrip"}[], and {bpref "resident-link-facts"}[].
*
  * *Future 64-bit native backends* (`arm64`, `x86_64`)
  * `arch = .bits64`
  * Reuses the exact same source semantics, FRO upstream handshake, `TypedImpureProgram .bits64`, and {bpref "artifact-refines"}[] against formal Lean 4 ISA models (Sail / LNSym).
:::

# Four-way theorem split

FIR v2 separates four concerns that earlier attempts conflated:

1. *Pipeline provenance:* how a module, its {bpref "decl-init-class"}[declaration init classes], and its initialization order are captured from Lean.
2. *Module-level static typing:* {bpref "typed-impure-program-checker"}[], verified against an executable checker over the 443-entry validation corpus.
3. *Behavioral soundness on actual compiler outputs:* {bpref "compiler-v2-refinement"}[] instantiating {bpref "artifact-refines"}[] and {bpref "no-exhaustion-within-headroom"}[] for one fixed {bpref "target-backend"}[`CompiledArtifact`] prior to any entry inputs, covering normal returns, defined failures, silent and reactive divergence, `goesWrong` prefixes, and run-evidenced resource exhaustion.
4. *Separate concrete backend coverage:* {bpref "tier1-coverage"}[] proved per concrete backend rather than over an unconstrained abstract backend.

# Reading order and parallel Codex workflow

This Blueprint is wired as a strict bottom-up import DAG with
`verso.blueprint.autoDeps := true` enabled per chapter so VBP checks real Lean
dependencies across chapters:

* {ref "arch-and-semantics"}[Word-size foundations and source machine] fixes `WordSize`, `ObjectLayoutLimits`, the 12-way `ImpureType` classifier, and the Final Impure LCNF operational model.
* {ref "source-execution"}[Execution, metering and behavioral refinement] develops exact fuel/meter accounting and proves the CompCert/CakeML refinement algebra (`Behavior.Refines.trans` and `artifactRefines_of_forward_oracle`).
* {ref "target-refinement"}[Wasm32 lowering, structured Talos and binary round-trip] presents the total `Lower.lean` surface, symbolic validator laws, structured Wasm frame lifting, byte-level binary round-trip, module transport, and resident link facts.
* {ref "counterexamples"}[Permanent counterexamples and statement probes] locks in all round-1 and round-2 statement meta-checks (`TargetProbes`), `AddressSpaceZero`, and the isolated legacy `Admission` draft holes.
* {ref "unified-frontier"}[Parallel Codex proof frontier] defines the non-overlapping open obligations driving parallel Codex workers across Tracks A–E toward {bpref "compiler-v2-refinement"}[].
* {ref "literature"}[Verified compiler literature] documents how FIR v2 relates to CompCert, CompCertO, CakeML, CertiCoq-Wasm, Perceus, Vellvm, and Sail/LNSym.
* {ref "proof-scope"}[FRO boundary, trust audit and corpus coverage] records the upstream FRO handshake, zero-axiom trust checks, and `lcnf-c-wasm` `bits32` differential coverage.
* {ref "evaluation-findings"}[VBP evaluation cases] tracks live `autoDeps := true` and frontier-query acceptance tests.
