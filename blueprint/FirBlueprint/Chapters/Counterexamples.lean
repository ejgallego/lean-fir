import Verso
import VersoManual
import VersoBlueprint
import FirBlueprint.Chapters.WasmAndBinary
import Fir.Compiler.TargetProbes
import Fir.Compiler.PrimitiveHeadroom
import FirTalos.Counterexamples.AddressSpaceZero
import FirBlueprint.Targets.Admission

open Verso.Genre Verso.Genre.Manual Informal
open Verso.Genre.Manual.InlineLean

set_option verso.blueprint.autoDeps true

#doc (Manual) "Permanent counterexamples and statement probes" =>
%%%
tag := "counterexamples"
%%%

Before proving a compiler correctness theorem, FIR v2 locks in permanent
kernel-checked negative theorems ensuring that broken theorem shapes—stuck
targets, arbitrary OOM, silent loops refining reactive servers, late source UB
excusing early miscompilation, hidden bad starts, and uniform address-space
vacuity—can never silently pass review.

# Statement meta-checks (`Fir.Compiler.TargetProbes`)

:::theorem "probe-no-silent-refines-reactive" (parent := "counterexamples") (owner := "root") (lean := "Fir.Compiler.TargetProbes.no_silent_refines_reactive, Fir.Compiler.TargetProbes.no_lost_silent_event")
A silent infinite loop can neither refine a reactive infinite event stream nor
drop a visible event emitted before silent divergence.
:::

:::theorem "probe-no-unwitnessed-oom" (parent := "counterexamples") (owner := "root") (lean := "Fir.Compiler.TargetProbes.no_unwitnessed_oom, Fir.Compiler.TargetProbes.no_wrong_world_at_full_oom")
Unwitnessed resource exhaustion (`ValidCut = False`) cannot refine any
terminating source run, and exhausting at the full source trace with a wrong
world is rejected even when `ValidCut` holds.
:::

:::theorem "probe-no-stuck-target" (parent := "counterexamples") (owner := "root") (lean := "Fir.Compiler.TargetProbes.no_stuck_target")
An empty/stuck target semantics (`TargetBehaves = fun _ _ => False`) can never
satisfy `ArtifactRefines` whenever a legal entry input exists.
:::

:::theorem "probe-no-dropped-before-wrong" (parent := "counterexamples") (owner := "root") (lean := "Fir.Compiler.TargetProbes.no_wrong_prefix_drop, Fir.Compiler.TargetProbes.no_dropped_before_wrong")
Both `Behavior.Refines` and `ArtifactRefines` reject a target that drops an
event emitted before a late source `goesWrong` fault (closing the `isSafe`
shortcut identified in Fable's `Probe2.lean`).
:::

:::theorem "probe-no-hidden-bad-start" (parent := "counterexamples") (owner := "root") (lean := "Fir.Compiler.TargetProbes.no_hidden_bad_start, Fir.Compiler.TargetProbes.headroom_ignores_unrelated_start")
Universal `allRelatedRefine` prevents a good related target start from hiding a
buggy related start, and `NoExhaustionWithinHeadroom` constrains only related
starts of legal inputs.
:::

:::theorem "probe-impure-type-canonical-12" (parent := "counterexamples") (owner := "semantics") (lean := "Fir.Compiler.TargetProbes.impureType_canonical_12, Fir.Compiler.TargetProbes.impureType_rejects_nonempty_univ")
Regression guard verifying that `ImpureType.ofExpr?` classifies all 12
canonical `LCNF.ImpureType.*` constants (including `lcVoid`) and rejects
non-empty universe lists.
:::

:::theorem "probe-nat-pow-not-frugal" (parent := "counterexamples") (owner := "root") (lean := "Fir.Compiler.Primitives.nat_pow_leaf, Fir.Compiler.Primitives.pow_answer, Fir.Compiler.Primitives.pow_must_exhaust_on_full_heap, Fir.Compiler.Primitives.pow_has_frugal_host")
Proves that any host implementing `Nat.pow` as Lean defines it must exhaust
memory on an already full 32-bit linear memory (`pow_must_exhaust_on_full_heap`),
and that under the frozen headroom-conditioned `Contract.Frugal`, every module
admits a related frugal host for the full `scalarPrimitives` table
(`pow_has_frugal_host`).
:::

# Legacy v1 refutations and isolated draft holes

:::theorem "address-space-zero-impossibility" (parent := "counterexamples") (owner := "wasm32") (lean := "FirTalos.Counterexamples.AddressSpaceZero.weaken, FirTalos.Counterexamples.AddressSpaceZero.cost_eq_zero, FirTalos.Counterexamples.AddressSpaceZero.safety_iff, FirTalos.Counterexamples.AddressSpaceZero.impossible_at_entry")
Proves that the v1 uniform address-space safety premise
(`ConcreteStructuredCurrentStepAddressSpaceSafety`) forces zero recorded
allocation cost and is impossible at entry—justifying FIR v2's run-indexed
`ValidCut` and headroom corollary.
:::

:::definition "legacy-admission-external-spec" (parent := "counterexamples") (owner := "vbp") (tags := "refuted, active-design") (lean := "FirBlueprint.Targets.externalSpec")
*Isolated legacy VBP draft hole (do NOT assign):* Retained solely as a live VBP
draft-hole fixture (`BP-FIR-02`). Refuted in `archive/pre-phase0-main` by
`UnboxRefutation` for every choice of `externalSpec`.
:::

:::theorem "legacy-admission-of-validation" (parent := "counterexamples") (owner := "vbp") (tags := "refuted, active-design") (lean := "FirBlueprint.Targets.admission_of_validation, FirBlueprint.Targets.return_of_validation")
*Isolated legacy VBP draft hole (do NOT assign):* Retained solely as a live VBP
draft-hole fixture comparing open-hole display against proved theorems. Replaced
in FIR v2 by {bpref "compiler-v2-refinement"}[].
:::
