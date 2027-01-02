module

public import FirTalos.ExportRoutingRefinementRuns
public import FirTalos.ExportRoutingRefinementInitializer
public import FirTalos.HostedExternalServiceBridge
public import FirTalos.HostedGeneralSimulation
public import FirTalos.HostedModel
public import Batteries.Tactic.OpenPrivate
import all FirTalos.HostedGeneralSimulation

/-!
# Reached cuts for arbitrary hosted exports

When a run exhausts a resource, invert initialization and the event
projection to recover the concrete import and its precise step. No
assumption about the source program is needed.
-/

@[expose] public section

set_option autoImplicit false

namespace FirTalos.HostedSteps

open Lean Fir.Compiler Fir.Compiler.Contract FirTalos.GenericTargetMachine

open private target_exhausted_validCut from FirTalos.HostedGeneralSimulation

theorem validCut_of_exhausted {reuse : FirTalos.Concrete.Hosting} {services : HostServices} {tgt : TargetOracle}
    {art : HostedArtifact} {symbol : HostedExport} {init : TargetInit}
    {tr : Array Observed} {w : Nat} {ev : ExhaustionWitness}
    (ordinary : OrdinaryTraps (services.trap tgt))
    (runs : (hostedModelIn reuse services).Behaves tgt art symbol init (.exhausted tr w ev)) :
    (hostedModelIn reuse services).ValidCut tgt art symbol init tr w ev := by
  change ∃ raw, instanceRunsIn reuse services tgt art symbol init raw ∧
    .exhausted tr w ev = keepHost init raw at runs
  rcases runs with ⟨raw, rawRun, behaviorEq⟩
  cases raw with
  | terminates rawTrace rawWorld result => cases behaviorEq
  | definedFail rawTrace rawWorld failure => cases behaviorEq
  | silentDiverges rawTrace rawWorld => cases behaviorEq
  | reacts stream => cases behaviorEq
  | goesWrong rawTrace => cases behaviorEq
  | exhausted rawTrace rawWorld rawEv =>
      simp only [keepHost] at behaviorEq
      cases behaviorEq
      let store := initializeInstance art init (services.externals tgt)
      unfold instanceRunsIn at rawRun
      dsimp only [store] at rawRun
      cases failed : store.host.failure? with
      | none =>
          have initReady : store.host.failure? = none := failed
          have rawAtRun : rawAtIn reuse services tgt art symbol init store
              (readInstance art init) (.exhausted tr w ev) := by
            simpa [instanceRunsIn, store, failed] using rawRun
          unfold rawAtIn at rawAtRun
          cases resolved : FirTalos.Concrete.resolveHostsIn reuse art.symbolic with
          | error error => simp [resolved] at rawAtRun
          | ok hosts =>
              cases selected : art.adapted.wasmModule.funcs[symbol.sourceIndex]? with
              | none => simp [resolved, selected] at rawAtRun
              | some f =>
                  simp only [resolved, selected] at rawAtRun
                  obtain ⟨out, traceRun, rawEq⟩ := rawAtRun
                  cases out with
                  | terminates trace world result => simp [filterMapEvents] at rawEq
                  | definedFail trace world failure => simp [filterMapEvents] at rawEq
                  | goesWrong trace => simp [filterMapEvents] at rawEq
                  | silentDiverges trace world => simp [filterMapEvents] at rawEq
                  | reacts stream =>
                      by_cases inf : InfinitelyObserved (services.observe tgt) stream <;>
                        simp [filterMapEvents, inf] at rawEq
                  | exhausted targetTrace targetWorld targetEv =>
                      have projected :
                          (Behavior.exhausted tr w ev : RawTargetBehavior) =
                          (Behavior.exhausted (targetTrace.filterMap (services.observe tgt))
                            targetWorld targetEv : RawTargetBehavior) := by
                        simpa [filterMapEvents] using rawEq
                      injection projected with traceEq worldEq evEq
                      cases traceRun with
                      | finite hStop =>
                          have cut := target_exhausted_validCut
                            services tgt art symbol init resolved selected initReady ordinary hStop
                          rw [← traceEq, ← worldEq, ← evEq] at cut
                          exact cut
                      | infinite path outcome => cases outcome
      | some failure => simp [store, failed] at rawRun

end FirTalos.HostedSteps


namespace FirTalos.ExportRoutingRefinement

open Lean Fir.LeanIR Fir.Compiler Fir.Compiler.Contract
open FirTalos.HostedSteps

/-- A representation of the one possible difference between target
behaviors after tail-call elimination. All resource fields except the
step number, as well as the visible prefix and world, must be identical. -/
inductive Retimed {R : Type} : Behavior Observed R ExhaustionWitness →
    Behavior Observed R ExhaustionWitness → Prop where
  | same (b) : Retimed b b
  | limit (tr w) (ev : ExhaustionWitness) (n : Nat) :
      Retimed (.exhausted tr w {ev with stepIndex := n}) (.exhausted tr w ev)

theorem Retimed.keep {a b : RawTargetBehavior} (time : Retimed a b) (init : TargetInit) :
    Retimed (keepHost init a) (keepHost init b) := by
  cases time with
  | same => exact .same _
  | limit tr w ev n => exact .limit tr w ev n

private theorem Retimed.exhausted {a : TargetBehavior}
    {tr : Array Observed} {w : Nat} {ev : ExhaustionWitness}
    (time : Retimed (.exhausted tr w ev) a) :
    ∃ old, a = .exhausted tr w old := by
  cases time <;> exact ⟨_,rfl⟩

/-- Re-establish the cut in the target machine. The trace and world facts
come from the earlier proof, including a prefix ending at a source fault. -/
theorem Retimed.refines {after before : TargetBehavior} {source : SourceBehavior}
    {rel : TargetResult → SourceResult → Prop}
    {old fresh : Array Observed → Nat → ExhaustionWitness → Prop}
    (time : Retimed after before)
    (actual : ∀ tr w ev, after = .exhausted tr w ev → fresh tr w ev)
    (proof : Behavior.Refines Eq rel old before source) :
    Behavior.Refines Eq rel fresh after source := by
  cases time with
  | same =>
    cases after with
    | exhausted tr w ev =>
      cases source <;> exact ⟨actual _ _ _ rfl,proof.2⟩
    | _ => cases source <;> exact proof
  | limit tr w ev n =>
    cases source <;> exact ⟨actual _ _ _ rfl,proof.2⟩

variable {reuse : FirTalos.Concrete.Hosting} {services : HostServices} {tgt : TargetOracle}
  {mod : Spec.Module} {entry : Name} {entries : Array Name}
  {src : Spec.ExternalOracle .bits32}

/-- Lift a comparison of initialized target runs to all three obligations
in `MeetsContract`. The hypotheses on the earlier machine are just
refinement of its reached runs and non-exhaustion within headroom. -/
theorem transfer_to_hosted
    (art : CompiledArtifact FirTalos.hostedBackend mod.program entries entry)
    (ordinary : OrdinaryTraps (services.trap tgt))
    (before : TargetInit → TargetBehavior → Prop)
    (cut : TargetInit → Array Observed → Nat → ExhaustionWitness → Prop)
    (matchRun : ∀ input init,
      LegalInput mod entry ((hostedModelIn reuse services).slots art.artifact) src
        ((hostedModelIn reuse services).HeapRel art.artifact) HostedAbiMatches art.abi input →
      RelatedStart ((hostedModelIn reuse services).HeapRel art.artifact) art input init →
      ∀ out, (hostedModelIn reuse services).Behaves tgt art.artifact art.exportSymbol init out →
      ∃ b, before init b ∧ Retimed out b)
    (simulation : ∀ input init,
      LegalInput mod entry ((hostedModelIn reuse services).slots art.artifact) src
        ((hostedModelIn reuse services).HeapRel art.artifact) HostedAbiMatches art.abi input →
      RelatedStart ((hostedModelIn reuse services).HeapRel art.artifact) art input init →
      ∀ b, before init b →
      ∃ s, SourceBehaves mod (Spec.stickyRcPolicy .bits32) src entry input s ∧
        Behavior.Refines Eq (ResultRel mod src ((hostedModelIn reuse services).HeapRel art.artifact))
          (cut init) b s)
    (fits : ∀ input init,
      LegalInput mod entry ((hostedModelIn reuse services).slots art.artifact) src
        ((hostedModelIn reuse services).HeapRel art.artifact) HostedAbiMatches art.abi input →
      RelatedStart ((hostedModelIn reuse services).HeapRel art.artifact) art input init →
      (hostedModelIn reuse services).FitsHeadroom art.artifact src tgt mod entry input init →
      ∀ tr w ev, ¬ before init (.exhausted tr w ev)) :
    MeetsContract (hostedModelIn reuse services) art src tgt := by
  refine ⟨⟨?_,?_,?_⟩,?_,?_⟩
  · intro input legal
    exact (hostedModelIn reuse services).startExists art input legal
  · intro _ init _ _
    obtain ⟨raw,run⟩ := (hostedModelIn reuse services).total tgt art.artifact art.exportSymbol init
    exact ⟨_,raw,run,rfl⟩
  · intro input init legal start out run
    obtain ⟨b,beforeRun,time⟩ := matchRun input init legal start out run
    obtain ⟨s,source,proof⟩ := simulation input init legal start b beforeRun
    refine ⟨s,source,time.refines ?_ proof⟩
    intro tr w ev eq
    subst out
    exact validCut_of_exhausted ordinary run
  · intro input init legal start budget tr w ev run
    obtain ⟨b,beforeRun,time⟩ := matchRun input init legal start _ run
    obtain ⟨old,rfl⟩ := time.exhausted
    exact fits input init legal start budget tr w old beforeRun
  · intro _ _ _ _ _ _ _ cut
    exact hostedModel.cut_real cut

end FirTalos.ExportRoutingRefinement


namespace FirTalos.ExportRoutingRefinement

open Lean Fir.LeanIR Fir.Wasm Fir.Wasm.Emit.CachedExport Fir.Compiler Fir.Compiler.Contract
open FirTalos.HostedSteps FirTalos.TailCallRefinement FirTalos.HostedTrace

variable {reuse : FirTalos.Concrete.Hosting} {services : HostServices} {tgt : TargetOracle}
  {mod : Spec.Module} {entry : Name} {entries : Array Name}
  {src : Spec.ExternalOracle .bits32} {init : TargetInit}
  {art : CompiledArtifact FirTalos.hostedBackend mod.program entries entry}
  {m n : Fir.Wasm.Module} {res : Fir.Wasm.Emit.TailCall.Result} {pre : AdaptedModule}

/-- The compiler's two validations suffice to recover an equivalent order
of transformations. Every lowered initializer has an unchanged body. -/
theorem reordered_of_compile {program : Fir.LeanIR.ImpureProgram}
    (a : CompiledArtifact FirTalos.hostedBackend program entries entry) :
    ∃ m n r, Reordered a m n r :=
  reorder_of_stable a fun _ lowered checked _ mem init =>
    Initializer.initializer_rewriteFunction_identity_of_lower_validate lowered checked mem init

/-- A fixed store has a fixed ordinary trap result. Resource exhaustion
instead records the exact step in the respective execution. -/
theorem RawMatch.retimed {post old : RawTargetBehavior}
    (stable : ∀ i j store, services.trap tgt i store = services.trap tgt j store)
    (matchRun : RawMatch services tgt init post old) : Retimed post old := by
  rcases matchRun with rfl | ⟨i,j,store,rfl,rfl⟩
  · exact .same _
  · rcases classifyHeapTrap_cases (viewEvents id) (services.trap tgt) store with
      ordinary | ⟨w,limit⟩
    · simp only [ordinary, stable i j store]
      exact .same _
    · simp only [limit, filterMapEvents]
      exact .limit _ _ {w with stepIndex := j} i

/-- Behavior of the original rows with the dispatch plan computed from
the original module and the export requests. -/
def ProtocolBehaves (reuse : FirTalos.Concrete.Hosting) (services : HostServices) (tgt : TargetOracle)
    (m : Fir.Wasm.Module) (entries : Array Name) (pre : AdaptedModule)
    (symbol : HostedExport) (init : TargetInit) (out : TargetBehavior) : Prop :=
  ∃ raw, protocolInstanceFromIn reuse (plan m entries) m pre.wasmModule
    symbol.sourceIndex services tgt init raw ∧ out = keepHost init raw

/-- Compare the public calls, including restoration of caller addresses.
The pre-pass translation only has to give the adapter layout. -/
theorem Reordered.behaviors (reordered : Reordered art m n res)
    (layout : AdaptedLayout m Fir.Wasm.Symbol.spelling pre)
    (stable : ∀ i j store, services.trap tgt i store = services.trap tgt j store)
    {input : SourceInput}
    (legal : LegalInput mod entry ((hostedModelIn reuse services).slots art.artifact) src
      ((hostedModelIn reuse services).HeapRel art.artifact) HostedAbiMatches art.abi input)
    (start : RelatedStart ((hostedModelIn reuse services).HeapRel art.artifact) art input init) :
    MatchingRuns Retimed
      ((hostedModelIn reuse services).Behaves tgt art.artifact art.exportSymbol init)
      (ProtocolBehaves reuse services tgt m entries pre art.exportSymbol init) :=
  MatchingRuns.map (keepHost init)
    (fun _ _ h => (RawMatch.retimed stable h).keep init)
    (reordered.instances reuse layout legal start services tgt)

/-- For any compiled entry, both directions and the comparison of any two
given runs hold for the actual target service. The theorem uses neither a
second compilation of the source nor an assumption about the linked code. -/
theorem compiled_behaviors (reuse : FirTalos.Concrete.Hosting)
    (art : CompiledArtifact FirTalos.hostedBackend mod.program entries entry)
    (src : Spec.ExternalOracle .bits32) (tgt : TargetOracle) :
    ∃ m pre, Fir.Wasm.lower mod.program = .ok m ∧ validateModule m = .ok () ∧
      AdaptedLayout m Fir.Wasm.Symbol.spelling pre ∧
      ∀ input init,
        LegalInput mod entry ((hostedModelIn reuse hostedServices).slots art.artifact) src
          ((hostedModelIn reuse hostedServices).HeapRel art.artifact) HostedAbiMatches art.abi input →
        RelatedStart ((hostedModelIn reuse hostedServices).HeapRel art.artifact) art input init →
        MatchingRuns Retimed
          ((hostedModelIn reuse hostedServices).Behaves tgt art.artifact art.exportSymbol init)
          (ProtocolBehaves reuse hostedServices tgt m entries pre art.exportSymbol init) := by
  obtain ⟨m,n,r,reordered⟩ := reordered_of_compile art
  obtain ⟨pre,layout⟩ := layout_of_checked m Fir.Wasm.Symbol.spelling reordered.valid
  refine ⟨m,pre,reordered.lowered,reordered.valid,layout,?_⟩
  intro input init legal start
  exact reordered.behaviors layout (fun _ _ _ => rfl) legal start

/-- Transfer refinement and the bound on resource use from the protocol on
the plain lowering to the actual public export. Both hypotheses concern
runs before either transformation. The proof obtains each final exhaustion
cut from the reached import, independently of the earlier step number. -/
theorem compiled_meetsContract_of_protocol {reuse : FirTalos.Concrete.Hosting}
    (art : CompiledArtifact FirTalos.hostedBackend mod.program entries entry)
    (src : Spec.ExternalOracle .bits32) (tgt : TargetOracle)
    (cut : TargetInit → Array Observed → Nat → ExhaustionWitness → Prop)
    (simulation : ∀ (m : Fir.Wasm.Module) (pre : AdaptedModule),
      Fir.Wasm.lower mod.program = .ok m → validateModule m = .ok () →
      AdaptedLayout m Fir.Wasm.Symbol.spelling pre → ∀ input init,
      LegalInput mod entry ((hostedModelIn reuse hostedServices).slots art.artifact) src
        ((hostedModelIn reuse hostedServices).HeapRel art.artifact) HostedAbiMatches art.abi input →
      RelatedStart ((hostedModelIn reuse hostedServices).HeapRel art.artifact) art input init →
      ∀ b, ProtocolBehaves reuse hostedServices tgt m entries pre art.exportSymbol init b →
      ∃ s, SourceBehaves mod (Spec.stickyRcPolicy .bits32) src entry input s ∧
        Behavior.Refines Eq (ResultRel mod src ((hostedModelIn reuse hostedServices).HeapRel art.artifact))
          (cut init) b s)
    (fits : ∀ (m : Fir.Wasm.Module) (pre : AdaptedModule),
      Fir.Wasm.lower mod.program = .ok m → validateModule m = .ok () →
      AdaptedLayout m Fir.Wasm.Symbol.spelling pre → ∀ input init,
      LegalInput mod entry ((hostedModelIn reuse hostedServices).slots art.artifact) src
        ((hostedModelIn reuse hostedServices).HeapRel art.artifact) HostedAbiMatches art.abi input →
      RelatedStart ((hostedModelIn reuse hostedServices).HeapRel art.artifact) art input init →
      (hostedModelIn reuse hostedServices).FitsHeadroom art.artifact src tgt mod entry input init →
      ∀ tr w ev, ¬ ProtocolBehaves reuse hostedServices tgt m entries pre art.exportSymbol init (.exhausted tr w ev)) :
    MeetsContract (hostedModelIn reuse hostedServices) art src tgt := by
  obtain ⟨m,pre,lowered,checked,layout,matchesRun⟩ := compiled_behaviors reuse art src tgt
  exact transfer_to_hosted (reuse := reuse) (services := hostedServices) art
    (hostedServices_ordinaryTraps tgt)
    (ProtocolBehaves reuse hostedServices tgt m entries pre art.exportSymbol) cut
    (fun input init legal start => (matchesRun input init legal start).1)
    (simulation m pre lowered checked layout) (fits m pre lowered checked layout)

end FirTalos.ExportRoutingRefinement
