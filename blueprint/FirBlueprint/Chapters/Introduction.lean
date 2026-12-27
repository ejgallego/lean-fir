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

# Current verification status (synced at `68976fe37`)

For a concise executive map of the compiler pipeline, three-tier proof
architecture, four-stage `Covers` architecture, TCB, and live scorecard, start
with the {ref "high-level-overview"}[High-Level Overview of FIR]. This chapter
provides the detailed multi-target architectural rationale and reading order,
reporting compiled Lean theorems directly and separating what is kernel-proved
today from what remains open toward {bpref "compiler-v2-refinement"}[].

## What is kernel-proved today

* *Target-independent source semantics, ownership & contract (`Fir/LeanIR/Spec/`, `Fir/Compiler/`):*
  `WordSize`-parametric Final Impure LCNF operational semantics
  ({bpref "v2-parametric-runtime"}[], {bpref "v2-parametric-step"}[]),
  sound executable module typing ({bpref "typed-impure-program-checker"}[],
  443/443 corpus entries), Tier 1 ownership preservation including persistent
  parent-backed field loans, borrowed array reads, and closure/wide/erased
  checking modes ({bpref "v2-source-preservation"}[], {bpref "v2-ownership-loans"}[],
  {bpref "v2-ownership-closure-rules"}[], {bpref "v2-ownership-closures"}[]),
  CompCert/CakeML 5+1 behavioral refinement ({bpref "behavior-refines-trans"}[],
  {bpref "artifact-refines"}[], {bpref "forward-oracle-to-backward"}[]), the
  top-level contract ({bpref "v2-compiler-goals"}[]: `CompilerV2Goal`, `Correct`,
  `Covers`, `SelfContained`, `BytesOnlyRuns` with `T.slots a = T.slots b`,
  `Interprets`), and Lean's leaf-primitive table ({bpref "v2-leaf-primitive-table"}[]:
  `scalarPrimitives`, `leafTable`) with its Wasm32 host
  ({bpref "v2-leaf-primitive-host"}[]).
* *Generated `apply_n` & 4-stage `Covers` pipeline (Stages 1–3 proved):*
  `Fir.Wasm.lower` synthesizes `fir_apply.<n>` dispatchers for closure sites
  ({bpref "wasm-generated-apply-n"}[]). Stage 1 ({bpref "v2-general-coverage"}[]),
  Stage 2 ({bpref "v2-routed-coverage"}[]), and Stage 3 ({bpref "v2-encode-coverage"}[])
  prove lowering, symbolic validation, self-tail elimination, export routing,
  name preparation, and binary encoding for accepted modules down to Stage 4
  resident linking (`compileBinaryArtifact_of_linked_valid`), while locking in
  3 admission counterexamples ({bpref "probe-general-coverage-admissions"}[]).
* *Tier 1 unified hosted Wasm32 contract & unconditional binary recovery ({bpref "v2-hosted-unified-contract"}[], {bpref "v2-hosted-validate"}[]):*
  `FirTalos.HostedSteps.compiled_meetsContract_of_noInternalGround` proves
  all three clauses of `MeetsContract` for *100% of `Accepted` compiled exports*
  of `FirTalos.hostedBackend`—`.regular`, `.closedLazy` (slotted and unslotted,
  warm and cold), and `.simpleGround`; both valued and `.void` return types;
  with or without direct self-tail rewrites; across both `Hosting` modes
  (`.frontier` and `.lists guard`) under the provably irreducible `noGround`
  side-condition (`bugs/FIR-BUG-wasm-none-ground-repeat-io.md`).
  `FirTalos.HostedValidate.artifacts_of_checked_binary` now closes the
  `.targetValidation` branch unconditionally, recovering hosted artifacts
  directly from any checked binary (including generated `apply_n` functions).
* *Tier 3 decoded-Wasm binary model & core runtime placement ({bpref "v2-binary-target-model"}[], {bpref "v2-core-helpers-ship"}[], {bpref "v2-binary-routed-constants"}[], {bpref "v2-runtime-decrement-adapt"}[], {bpref "v2-reset-reuse-placed"}[]):*
  `FirTalos.Binary.BinaryModel.binaryModel` proves `BytesOnlyRuns binaryModel`
  and `SelfContained binaryModel`. `compiled_core_ships` proves all 17 core
  resident helper families ship unchanged; `binaryMeetsContract_constants_of_binary`
  proves full 3-clause `MeetsContract binaryModel` across `.regular`,
  `.closedLazy`, and `.simpleGround` entries (valued and `.void`) with cold and
  warm constants directly from the binary artifact.
  `RuntimeDecrementAdapt` and `RuntimeDecrementContract.binary_regular_placed_of_smallRun_allResults`
  derive both front adaptations and initial-frame tagged-local bounds from the
  checked binary for all result shapes (leaving only dynamic `SmallRun` when the
  release pass runs), and `ResetReuseOpsPlaced` / `LinkerResetReuse` close
  unemitted `.reset`, `.reuse`, `.usizeProj`, and `.usizeSet` ops in binary
  linker placement and operations.
* *Tier 3 concrete resident external helper contracts ({bpref "v2-binary-external-words"}[], {bpref "v2-binary-fixed-width"}[], {bpref "v2-binary-array-size"}[], {bpref "v2-binary-string-reads"}[], {bpref "v2-binary-nat-decisions"}[], {bpref "v2-binary-fixed-width-nat"}[]):*
  Beyond the parametric word/scalar bridge, concrete resident helper placement
  and end-to-end `MeetsContract binaryModel` are now kernel-proved for:
  (1) fixed-width and `USize` scalar externals (plus the executable certified
  compiler `ExternalWords.compileWidth`);
  (2) `Array.size` import-to-helper linkage (`ExternalArraySize`);
  (3) all 7 zero-position `String` and `ByteArray` reads (`ByteArray.size`,
  `ByteArray.uget`, `String.compare`, `String.decEq`, `String.decidableLT`,
  `String.utf8ByteSize`, `String.length`);
  (4) `Nat` and `Int` decision primitives across warm/cold constants under
  canonical/immediate arguments (`NatDecisionContract`); and
  (5) all 16 `Nat` ↔ fixed-width conversions (`LinkerFixedWidthNat`,
  `FixedWidthNatContract`). The joint operation for `USize.repr` now uses
  the exact allocation size ({bpref "probe-usize-repr-capacity-mismatch"}[]).

## What remains open toward full `CompilerV2Goal`

1. *Stage 4 `Covers` (`LinkCoverage`):* Connect Stage 3 (`EncodeCoverage`,
   `prepared_then_routed_ok_of_accepted`) through `ResidentPanicReport.link`
   (`ResidentLinker` + `ResidentDeadCode`) to `compileBinaryArtifact_of_linked_valid`,
   closing `Covers typedBinaryBackend`.
2. *Dynamic `SmallRun` for checked-decrement specialization:* Discharge the
   remaining dynamic `DecrementPass.SmallRun` premise in
   `binary_regular_placed_of_smallRun_allResults` when the release pass is
   active.
3. *Remaining resident external helper families:* Prove resident allocating
   `Nat`/`Int` arithmetic (`add`, `sub`, `mul`, `div`, `mod`, shifts),
   multi-limb `String` position ops (addressing
   `FIR-BUG-wasm-none-string-pos-multilimb-nat`), and `Array` read/update helpers.
   Compose the proved joint entries, including `USize.repr`, into a program contract.
4. *Linked closures.* Compose the match and projection operations
   ({bpref "v2-joint-closure-operations"}[]) with the rest of the table.
   The program simulation must preserve the idle or pending application
   state, including both closure globals.
5. *Boundary decisions:* Resolve the `noGround`
   (`FIR-BUG-wasm-none-ground-repeat-io`), public-report observer
   (`FIR-BUG-wasm-none-public-report-collision`), and erased-admission
   boundaries ({bpref "probe-general-coverage-admissions"}[]).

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

* {ref "high-level-overview"}[High-Level Overview of FIR] gives a fast visual and tabular guide to the pipeline, 3-tier proof architecture, 4-stage `Covers` architecture, TCB, and live `68976fe37` scorecard.
* {ref "arch-and-semantics"}[Word-size foundations and source machine] fixes `WordSize`, `ObjectLayoutLimits`, the 12-way `ImpureType` classifier, and the Final Impure LCNF operational model.
* {ref "source-execution"}[Execution, metering and behavioral refinement] develops exact fuel/meter accounting and proves the CompCert/CakeML refinement algebra (`Behavior.Refines.trans` and `artifactRefines_of_forward_oracle`).
* {ref "target-refinement"}[Wasm32 lowering, structured Talos and binary round-trip] presents the total `Lower.lean` surface, symbolic validator laws, structured Wasm frame lifting, byte-level binary round-trip, module transport, and resident link facts.
* {ref "counterexamples"}[Permanent counterexamples and statement probes] locks in all round-1 and round-2 statement meta-checks (`TargetProbes`), `AddressSpaceZero`, and the isolated legacy `Admission` draft holes.
* {ref "unified-frontier"}[Parallel Codex proof frontier] defines the non-overlapping open obligations driving parallel Codex workers across Tracks A–E toward {bpref "compiler-v2-refinement"}[].
* {ref "literature"}[Verified compiler literature] documents how FIR v2 relates to CompCert, CompCertO, CakeML, CertiCoq-Wasm, Perceus, Vellvm, and Sail/LNSym.
* {ref "proof-scope"}[FRO boundary, trust audit and corpus coverage] records the upstream FRO handshake, zero-axiom trust checks, and `lcnf-c-wasm` `bits32` differential coverage.
* {ref "evaluation-findings"}[VBP evaluation cases] tracks live `autoDeps := true` and frontier-query acceptance tests.
