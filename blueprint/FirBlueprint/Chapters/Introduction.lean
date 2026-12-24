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
