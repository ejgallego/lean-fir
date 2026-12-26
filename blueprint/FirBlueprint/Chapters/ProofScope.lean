import Verso
import VersoManual
import VersoBlueprint
import FirBlueprint.Chapters.UnifiedFrontier
import Fir.LeanIR.PassCorrectness
import FirBlueprint.Targets.V2Core

open Verso.Genre Verso.Genre.Manual Informal
open Verso.Genre.Manual.InlineLean

set_option verso.blueprint.autoDeps true

#doc (Manual) "FRO boundary, trust audit and corpus coverage" =>
%%%
tag := "proof-scope"
%%%

# Proposed upstream FRO handshake (`Lean → Final Impure LCNF`)

Upstream compilation from Lean 4 source to Final Impure LCNF is owned by FRO
colleagues. FIR assumes the following proposed upstream contract (pending FRO
agreement on the 6-item handshake in `docs/fro-handshake-questions.md`):

* *Word-size-parametric semantics:* FRO proves `Lean → Final Impure LCNF`
  parametrically in `arch : WordSize` (`bits32` and `bits64`), composing with
  FIR's {bpref "compiler-v2-refinement"}[] via {bpref "behavior-refines-trans"}[].
* *Module-level `TypedImpureProgram`:* canonical `ImpureType.ofExpr?`,
  non-recursive lexical `jp`, saturated `.fap`, boxed-ABI `.pap`, non-empty
  `.fvar`, normalized `cases` (with reachable discriminator coverage or explicit
  `.goesWrong`), heap-only `isShared`, and `DeclInitClass` + init order.
* *Dynamic invariants:* `ExpandResetReuse` ghost open-slot discipline,
  single-threaded sticky RC freezing at `INT_MAX = 2^31 - 1`, `persistent = true`
  RC erasure validity, and `void`/`erased` parameter erasure discipline.

:::definition "phase-pass-interfaces" (parent := "semantics") (owner := "semantics") (lean := "Fir.LeanIR.PhaseSemantics, Fir.LeanIR.SamePhaseCorrectOn, Fir.LeanIR.LoweringCorrect")
Phase-indexed pass-correctness interfaces retained from `Fir/LeanIR/PassCorrectness.lean`
(to be lifted from terminating-only `Evaluates` onto {bpref "behavior-refines"}[]
for direct FRO composition).
:::

# Trust audit, zero axioms, and headline coverage metrics

:::theorem "v2-core-axiom-audit" (parent := "contract") (owner := "root") (lean := "FirBlueprint.Targets.V2Core.v2_refines_trans_audit")
Zero custom axioms under `Fir/` and `integration/talos/FirTalos/`: `make check`
and `make blueprint-targets` enforce standard Lean kernel axioms only
(`propext`, `Classical.choice`, `Quot.sound`) across all production libraries
and non-draft Blueprint targets.
:::

* *Differential `bits32` oracle:* Because native `x86_64` Lean cannot validate
  32-bit `UInt32` heap boxing or 32-bit `USize` wrapping, FIR v2 uses
  `integration/lcnf-c-wasm/` (`wasm32-wasip1` / Emscripten) as the ground-truth
  `bits32` differential oracle alongside V8 / Talos validation.
* *Headline progress metric:* Real corpus coverage—the fraction of the 443
  validation corpus entries accepted by the sound executable
  {bpref "typed-impure-program-checker"}[] and verified end-to-end—not raw
  Blueprint node counts.
* *Call-stack depth trust boundary:* Talos models unbounded call stacks while
  real Wasm engines and native CPUs enforce finite stack limits; call-stack
  overflow is an explicit trust boundary for Tiers 1–2 and modeled via
  `ResourceKind.callStack` in Tier 3 and native 64-bit backends.
* *Bytes-only binary trust boundary:* In Tier 3 ({bpref "v2-binary-target-model"}[]),
  `binaryModel` decodes and executes `.wasm` bytes directly
  (`compileBinaryArtifact_decodes`) and proves `BytesOnlyRuns binaryModel`
  (equal bytes and equal slot-name tables produce identical runs) and
  `SelfContained binaryModel` (zero decoded imports), so the companion
  `linked` / `source` modules and encoding proof cannot influence target
  execution.
