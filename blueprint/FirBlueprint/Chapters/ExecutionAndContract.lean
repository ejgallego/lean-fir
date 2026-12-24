import Verso
import VersoManual
import VersoBlueprint
import FirBlueprint.Chapters.ArchAndSemantics
import Fir.LeanIR.SourceFuel
import Fir.LeanIR.SourceSafety
import Fir.LeanIR.SourceMeter
import Fir.LeanIR.ExternalReplay
import Fir.Compiler.Target

open Verso.Genre Verso.Genre.Manual Informal
open Verso.Genre.Manual.InlineLean

set_option verso.blueprint.autoDeps true

#doc (Manual) "Execution, metering and behavioral refinement" =>
%%%
tag := "source-execution"
%%%

This chapter covers two backend-independent pillars shared across Pure Wasm32
and future `arm64`/`x86_64` backends: (1) exact fuel, safety, metering, and
external-replay combinators for the executable interpreter, and (2) the
CompCert/CakeML behavioral refinement algebra in `Fir.Compiler.Target`.

# Exact fuel, safety, metering and external replay

:::theorem "source-fuel-accounting" (parent := "semantics") (owner := "semantics") (lean := "Fir.LeanIR.Impure.SourceFuel.execSteps_of_run_outOfFuel, Fir.LeanIR.Impure.SourceFuel.execSteps_trans_exact, Fir.LeanIR.Impure.SourceFuel.run_after_steps, Fir.LeanIR.Impure.SourceFuel.exhausted_iff, Fir.LeanIR.Impure.SourceFuel.done_iff, Fir.LeanIR.Impure.SourceFuel.result_iff, Fir.LeanIR.Impure.SourceFuel.evaluates_iff_eventually_done")
Exact fuel accounting for the executable interpreter: `run fuel` consumes one
unit per transition and one additional unit for terminal inspection, exposing
the exact intermediate `MachineState` on exhaustion and characterizing
`ExecEvaluates` as eventual completion for all fuel `≥ count + 1`.
:::

:::definition "source-safety-guard" (parent := "semantics") (owner := "semantics") (lean := "Fir.LeanIR.Impure.SourceSafety.SafeThrough, Fir.LeanIR.Impure.SourceSafety.SafeThrough.of_invariant, Fir.LeanIR.Impure.SourceSafety.GuardedRun")
Prefix-local safety and resource-reserve predicates (`SafeThrough` and
`GuardedRun`) that charge only advancing steps and require no termination
assumption on unfinished prefixes.
:::

:::theorem "source-meter" (parent := "semantics") (owner := "semantics") (lean := "Fir.LeanIR.Impure.SourceMeter.measure, Fir.LeanIR.Impure.SourceMeter.Exact, Fir.LeanIR.Impure.SourceMeter.run_eq, Fir.LeanIR.Impure.SourceMeter.safe_iff, Fir.LeanIR.Impure.SourceMeter.sufficient_iff, Fir.LeanIR.Impure.SourceMeter.resume, Fir.LeanIR.Impure.SourceMeter.ChargedSteps")
A single executable metering pass computes the exact least resource reserve
making an inspected prefix safe (`safe_iff`), preserves exhausted residual
states (`run_eq`), and composes additively across resumed prefixes (`resume`).
:::

:::theorem "external-replay-inclusion" (parent := "semantics") (owner := "semantics") (lean := "Fir.LeanIR.Impure.ExternalReplay.Included, Fir.LeanIR.Impure.ExternalReplay.Included.replay, Fir.LeanIR.Impure.ExternalReplay.Included.evaluates")
Inclusion of successful external responses preserves both `run` and
`SourceMeter.measure` at every fuel bound for returned computations.
:::

# CompCert/CakeML behavioral refinement algebra

:::definition "trace-and-stream-relations" (parent := "contract") (owner := "root") (lean := "Fir.Compiler.RelComp, Fir.Compiler.TraceRel, Fir.Compiler.TracePrefixRel, Fir.Compiler.StreamRel, Fir.Compiler.StreamPrefixRel")
Heterogeneous indexed trace, prefix, and infinite-stream relations supporting
cross-pass relational composition (`RelComp`) without requiring source and
target events to share one Lean type.
:::

:::definition "defined-failure-and-exhaustion" (parent := "contract") (owner := "root") (lean := "Fir.Compiler.DefinedFailure, Fir.Compiler.ResourceKind, Fir.Compiler.ExhaustionWitness")
Separates observable operational failures (`panic`, `externalRefusal`) from
structured machine resource categories (`heapMemory`, `callStack`,
`tableOrCode`) and concrete `ExhaustionWitness` records.
:::

:::definition "compiler-behavior" (parent := "contract") (owner := "root") (lean := "Fir.Compiler.Behavior, Fir.Compiler.Behavior.isSafe, Fir.Compiler.Behavior.MatchesWrongPrefix")
CompCert 5+1 program behaviors: `terminates`, `definedFail`, exact
`silentDiverges`, infinite `reacts` streams, `goesWrong` retaining the visible
prefix prior to UB, and separate typed `exhausted` outcomes.
:::

:::definition "behavior-refines" (parent := "contract") (owner := "root") (lean := "Fir.Compiler.Behavior.Refines")
Heterogeneous behavioral refinement parameterized by `EventRel`, `ResultRel`,
and `ValidCut`: requires exact trace/world agreement on `terminates`,
`definedFail`, and `silentDiverges`, pointwise stream agreement on `reacts`,
visible prefix preservation on `goesWrong`, and valid cuts on `exhausted`.
:::

:::theorem "behavior-refines-refl" (parent := "contract") (owner := "root") (lean := "Fir.Compiler.Behavior.Refines.refl")
Reflexivity of `Behavior.Refines` on equal event/result relations whenever
exhaustion outcomes satisfy `ValidCut`.
:::

:::theorem "behavior-refines-trans" (parent := "contract") (owner := "root") (lean := "Fir.Compiler.Behavior.Refines.trans")
Full heterogeneous transitivity of `Behavior.Refines` across all 6×6×6 behavior
combinations, including two successive exhaustion cuts and `goesWrong` prefix
dichotomies—enabling vertical composition from FRO (`Lean → LCNF`) through FIR
(`LCNF → Wasm32 / arm64 / x86_64`) and Tier 3 linking.
:::

:::definition "target-backend" (parent := "contract") (owner := "root") (lean := "Fir.Compiler.TargetBackend, Fir.Compiler.CompiledArtifact")
Multi-export target backend interface parameterized by `arch : WordSize`,
supporting both single-entry Wasm32 modules and multi-symbol native object
images (`arm64` / `x86_64`), together with `CompiledArtifact` fixing one
compiled artifact, export symbol, and ABI before any inputs exist.
:::

:::definition "artifact-refines" (parent := "contract") (owner := "root") (lean := "Fir.Compiler.ArtifactRefines")
Whole-program backward behavioral refinement for a fixed `CompiledArtifact`:
enforces non-vacuous `startExists`, `targetTotal` (defeating stuck targets), and
universal `allRelatedRefine` across ALL related starts with run-indexed
`ValidCut targetInit` and live `goesWrong` prefix preservation (no `isSafe`
shortcut).
:::

:::definition "no-exhaustion-within-headroom" (parent := "contract") (owner := "root") (lean := "Fir.Compiler.NoExhaustionWithinHeadroom")
Headroom non-exhaustion corollary scoped to `LegalInput` and `RelatedStart`:
paired with `ArtifactRefines` and a concrete non-vacuous `FitsHeadroom` witness,
defeats trivial always-OOM compilers.
:::

:::theorem "forward-oracle-to-backward" (parent := "contract") (owner := "root") (lean := "Fir.Compiler.artifactRefines_of_forward_oracle")
CakeML-style backward refinement from forward simulation under a fixed
deterministic external oracle pair `(srcOracle, tgtOracle)` quantified outside
the theorem, avoiding unsatisfiable cross-branch constraints under relational
external specs.
:::

# Open execution & oracle obligations (Track A)

:::definition "v2-source-meter-oracle" (parent := "frontier") (owner := "semantics") (uses := "source-fuel-accounting, source-meter, external-replay-inclusion, v2-parametric-runtime, v2-parametric-step")
*Open obligation (Track A):* Parameterize `SourceFuel`, `SourceSafety`,
`SourceMeter`, and `ExternalReplay` by `arch : WordSize`, generalize
`SourceMeter.Meter` to `(pre, post)` states (for response-sized external
allocations), and extend `ExternalReplay` to `definedFail` and divergence.
(`ExternalOracle.Admissible`, separating public I/O from private runtime
primitives with immutable before/after `ObservableValue` snapshots, is already
landed in `Fir/LeanIR/Spec/`.)
:::
