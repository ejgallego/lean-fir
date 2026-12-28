import FirTalos.HostedExecution
import Fir.Compiler.EmptyStart
import FirTalos.HostedSlotted
import FirTalos.HostedCacheState

/-!
# Hosted target model and scalar module correctness

A service implementation supplies the physical external-call boundary.
This file proves the laws of the resulting model. The scalar fragment
needs no assumption about external replies because its programs make
no imports. It still uses the actual resolver, adapter and machine.
-/

namespace FirTalos.HostedSteps

open Lean Fir.LeanIR Fir.Compiler Fir.Compiler.Contract
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open FirTalos.Concrete FirTalos.Correctness FirTalos.GenericTargetMachine
open FirTalos.HostedTrace
open Fir.Compiler.Primitives

variable {services : HostServices} {oracle : TargetOracle}
  {art : HostedArtifact} {symbol : HostedExport} {init : TargetInit}
  {mod : Spec.Module} {entry : Name} {entries : Array Name}
  {src : Spec.ExternalOracle .bits32} {decl : Spec.Decl} {t : ScalarType}

def instanceRunsIn (reuse : FirTalos.Concrete.Hosting) (services : HostServices) (oracle : TargetOracle)
    (art : HostedArtifact) (symbol : HostedExport) (init : TargetInit)
    (raw : RawTargetBehavior) : Prop :=
  let store := initializeInstance art init (services.externals oracle)
  if store.host.failure?.isSome then raw = .goesWrong #[]
  else rawAtIn reuse services oracle art symbol init store (readInstance art init) raw

@[inherit_doc instanceRunsIn] abbrev instanceRuns := instanceRunsIn .frontier

/-- The independent structured path must also be reachable by this
machine's supported instructions. An unsupported instruction before the
witness index would already have ended the run. -/
def reachedPrefixIn (reuse : FirTalos.Concrete.Hosting) (services : HostServices) (oracle : TargetOracle)
    (art : HostedArtifact) (symbol : HostedExport) (init : TargetInit)
    (store : Wasm.Store Host) (length : Nat) : Prop :=
  ∀ (hosts : FirTalos.Concrete.ResolvedHosts) (f : Wasm.Function),
    FirTalos.Concrete.resolveHostsIn reuse art.symbolic = .ok hosts →
    art.adapted.wasmModule.funcs[symbol.sourceIndex]? = some f →
    ∃ state, atTime (returnMachine (readInstance art init) (services.trap oracle)
      art.adapted.wasmModule hosts.env) (entryFrame store f init) length = .inr state

@[inherit_doc reachedPrefixIn] abbrev reachedPrefix := reachedPrefixIn .frontier

/-- Initialization must finish before execution reaches any import. -/
def instanceCutIn (reuse : FirTalos.Concrete.Hosting) (services : HostServices) (oracle : TargetOracle)
    (art : HostedArtifact) (symbol : HostedExport) (init : TargetInit)
    (tr : Array Observed) (world : Nat) (ev : ExhaustionWitness) : Prop :=
  let store := initializeInstance art init (services.externals oracle)
  store.host.failure? = none ∧
    reachedPrefixIn reuse services oracle art symbol init store ev.stepIndex ∧
    cutAtIn reuse (services.trap oracle) (services.observe oracle) art symbol init store tr world ev

@[inherit_doc instanceCutIn] abbrev instanceCut := instanceCutIn .frontier

def instanceSlots (art : HostedArtifact) : List Name :=
  (cacheDeclarations art.symbolic).map Prod.fst

theorem instanceRuns_slotted {reuse : FirTalos.Concrete.Hosting} {tr : Array Observed} {w : Nat} {r : RawTargetResult}
    (initial : ∀ c ∈ init.state.caches, c.1 ∈ instanceSlots art)
    (run : instanceRunsIn reuse services oracle art symbol init (.terminates tr w r)) :
    ∀ c ∈ r.final.caches, c.1 ∈ instanceSlots art := by
  unfold instanceRunsIn at run
  dsimp only at run
  split at run
  · contradiction
  unfold rawAtIn at run
  cases resolved : FirTalos.Concrete.resolveHostsIn reuse art.symbolic <;>
    cases selected : art.adapted.wasmModule.funcs[symbol.sourceIndex]? <;>
    simp only [resolved, selected] at run
  all_goals try contradiction
  obtain ⟨out, steps, eq⟩ := run
  cases out <;> simp only [filterMapEvents] at eq <;> try contradiction
  case reacts => split at eq <;> contradiction
  cases eq
  exact returnMachine_slotted (readInstance_slotted initial) (services.failed oracle) steps

/-- A family of hosted models over the concrete Talos machine. Export
indices and closure tables come from the compiled artifact. The budget
records the heap charge, small-run bounds and frugal-host premises.
Absence of exhaustion under these premises is a separate obligation.
With `reuse` the hosts allocate in released blocks, as the emitted code does. -/
def hostedModelIn (reuse : FirTalos.Concrete.Hosting) (services : HostServices) : TargetModel FirTalos.hostedBackend where
  HeapRel a := MemRel reuse (ClosureTables.ofModule a.symbolic)
  AbiMatches := HostedAbiMatches
  Runs := instanceRunsIn reuse services
  ValidCut := instanceCutIn reuse services
  FitsHeadroom := chargedBudgetIn reuse
  imports a := a.symbolic.imports.toList.filterMap (·.declaration?)
  slots := instanceSlots
  mapped := fun h live => HeapRel.mapped h.heap live
  closures a := moduleClosures a.symbolic
  represents := fun own small known =>
    have ⟨_, map, rel⟩ := HeapRel.represents_canonical (ClosureTables.ofModule_cover _) own small known
    ⟨_, map, MemRel.emptied reuse rel.1 rel.2.1 rel.2.2⟩
  abi := hostedBackend_abi
  total := by
    intro tgt a exp start
    unfold instanceRunsIn
    dsimp only
    by_cases failed : (initializeInstance a start (services.externals tgt)).host.failure?.isSome
    · exact ⟨_, by rw [ite_eq_left failed]⟩
    · simp only [ite_eq_right failed]
      exact rawAtIn_total _ _ _ _ _ _ _ _
  deterministic := by
    intro tgt a exp start b c run other
    unfold instanceRunsIn at run other
    dsimp only at run other
    split at run
    next fail => rw [ite_eq_left fail] at other; exact run.trans other.symm
    next ok => rw [ite_eq_right ok] at other; exact rawAtIn_unique run other
  slotted := instanceRuns_slotted
  HostRel a := MemRel reuse (ClosureTables.ofModule a.symbolic)
  roomy := by
    intro m entries entry art prims src tgt input hosts frugal legal small
    exact chargedBudgetIn.roomy art hosts frugal legal small

@[inherit_doc hostedModelIn] abbrev hostedModel := hostedModelIn .frontier

private theorem entry_no_failure (art : HostedArtifact) (init : TargetInit)
    (ext : ConcreteExternalImpl) : (entryStore art init ext).host.failure? = none := rfl

theorem hostedModel.behaves_empty (services : HostServices) (oracle : TargetOracle)
    (compiled : CompiledArtifact FirTalos.hostedBackend mod.program entries entry)
    {hosts : FirTalos.Concrete.ResolvedHosts}
    (resolved : FirTalos.Concrete.resolveHosts compiled.artifact.symbolic = .ok hosts)
    (empty : compiled.artifact.symbolic.initializers = #[])
    (init : TargetInit) (out : TargetBehavior) :
    (hostedModel services).Behaves oracle compiled.artifact compiled.exportSymbol init out ↔
      localBehaves (services.externals oracle) (services.trap oracle) (services.observe oracle)
        compiled.artifact compiled.exportSymbol init out := by
  obtain ⟨_,_,f,selected,_⟩ := compiled_function compiled
  simp only [TargetModel.Behaves, hostedModel, hostedModelIn, instanceRunsIn, initializeInstance_empty empty,
    readInstance_empty empty]
  exact rawAt_iff_local services oracle resolved selected init out

/-- Every strict cut, even outside the scalar fragment, produces the
claimed target exhaustion. Only the prefix needs to be live. The final
step follows from the independent direct import trap. -/
theorem hostedModel.cut_real {reuse : FirTalos.Concrete.Hosting}
    {trace : Array Observed} {world : Nat} {ev : ExhaustionWitness}
    (cut : (hostedModelIn reuse services).ValidCut oracle art symbol init trace world ev) :
    (hostedModelIn reuse services).Behaves oracle art symbol init (.exhausted trace world ev) := by
  let store := initializeInstance art init (services.externals oracle)
  obtain ⟨ready, progress, hosts, f, raw, resolved, selected, edge, classified, rfl⟩ := cut
  obtain ⟨state, live⟩ := progress hosts f resolved selected
  let start := entryFrame store f init
  let machine := returnMachine (readInstance art init) (services.trap oracle)
    art.adapted.wasmModule hosts.env
  have reached : atTime machine start ev.stepIndex = .inr edge.state := by
    rcases followWithTerminal hostedAtomic (fun s => s.host.runtime.trace)
        (readReturn (readInstance art init))
        (classifyHeapTrap (viewEvents id) (services.trap oracle))
        (completeWithTerminal _ _ _ _) edge.path with path | ⟨t, wrong⟩
    · exact path
    · change atTime machine start ev.stepIndex = .inl (.goesWrong t) at wrong
      change atTime machine start ev.stepIndex = .inr state at live
      rw [live] at wrong
      contradiction
  have terminal : atTime machine start (ev.stepIndex + 1) =
      .inl (.exhausted raw world ev) := by
    rw [atTime_succ, reached]
    simp [machine,returnMachine,targetStepWithTerminal,edge.control,edge.imported,
      edge.failed,classified]
  refine ⟨filterMapEvents (services.observe oracle) init.world (.exhausted raw world ev : HostedOutcome), ?_, rfl⟩
  change instanceRunsIn reuse services oracle art symbol init _
  simp only [instanceRunsIn, ready, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
    rawAtIn, resolved, selected]
  exact ⟨_,.finite terminal,rfl⟩

private theorem change_cut_of_not_exhausted
    {rel : TargetResult → SourceResult → Prop} {b : TargetBehavior} {s : SourceBehavior}
    {first second : Array Observed → Nat → ExhaustionWitness → Prop}
    (nonexhausted : ∀ tr w ev, b ≠ .exhausted tr w ev)
    (ref : Behavior.Refines Eq rel first b s) : Behavior.Refines Eq rel second b s := by
  cases b
  case exhausted tr w ev => exact False.elim (nonexhausted tr w ev rfl)
  all_goals cases s <;> exact ref

/-- Every accepted regular entry returning a scalar in an arbitrary
compiled scalar module meets the contract of the hosted model. This is
independent of the host's answers, the cache snapshot, and the cursor. -/
theorem ScalarProgram.meetsContract
    (fragment : ScalarProgram mod.program)
    (compiled : CompiledArtifact FirTalos.hostedBackend mod.program entries entry)
    (accepted : Accepted mod entry) (admissible : Spec.ExternalOracle.Admissible mod src)
    (found : mod.program.findDecl? entry = some decl)
    (regular : (mod.metaOf entry).initClass = .regular)
    (scalar : ImpureType.ofExpr? decl.type = some (.scalar t))
    (services : HostServices) (oracle : TargetOracle) :
    MeetsContract (hostedModel services) compiled src oracle := by
  apply (meets_contract_iff (H := HeapRel (ClosureTables.ofModule compiled.artifact.symbolic))
    (hostedModel services) compiled rfl src oracle).mpr
  obtain ⟨_, empty, resolved⟩ := fragment.compiled compiled accepted
  have runs := hostedModel.behaves_empty services oracle compiled resolved empty
  obtain ⟨refines, noExhaustion, _⟩ := fragment.refines compiled accepted admissible found
    regular scalar (services.externals oracle) (services.trap oracle) (services.observe oracle)
  refine ⟨⟨refines.startExists, ?_, ?_⟩, ?_, ?_⟩
  · intro input init legal related
    obtain ⟨b, execution⟩ := refines.targetTotal input init legal related
    exact ⟨b, (runs init b).mpr execution⟩
  · intro input init legal related b run
    obtain ⟨s, source, ref⟩ := refines.allRelatedRefine input init legal related b
      ((runs init b).mp run)
    refine ⟨s,source,change_cut_of_not_exhausted ?_ ref⟩
    intro tr w ev eq
    subst b
    exact noExhaustion input init legal related trivial tr w ev ((runs init _).mp run)
  · intro input init legal related _ tr w ev run
    exact noExhaustion input init legal related trivial tr w ev ((runs init _).mp run)
  · intro input init legal related tr w ev cut
    exact hostedModel.cut_real cut

open private concreteOfScalar from Fir.Compiler.EmptyStart

/-- The contract applies to a real input at every unary scalar signature.
Every scalar value has a physical lane, and execution from the initial
memory and empty cache terminates with a concrete result and no events. -/
theorem ScalarProgram.unary_terminates
    (fragment : ScalarProgram mod.program)
    (compiled : CompiledArtifact FirTalos.hostedBackend mod.program entries entry)
    (accepted : Accepted mod entry) (admissible : Spec.ExternalOracle.Admissible mod src)
    (found : mod.program.findDecl? entry = some decl)
    (regular : (mod.metaOf entry).initClass = .regular)
    (scalar : ImpureType.ofExpr? decl.type = some (.scalar t))
    {param : Spec.Param} (unary : decl.params = #[param])
    (value : Spec.ScalarValue .bits32)
    (paramType : ImpureType.ofExpr? param.type = some (.scalar value.type))
    (services : HostServices) (oracle : TargetOracle) :
    let model := hostedModel services
    let input : SourceInput := ⟨#[.scalar value], [], {}⟩
    ∃ arg result : ConcreteValue,
      let init : TargetInit := ⟨#[arg], [], ⟨MemoryState.initial, []⟩, 0⟩
      LegalInput mod entry (model.slots compiled.artifact) src
        (model.HeapRel compiled.artifact) model.AbiMatches compiled.abi input ∧
      RelatedStart (model.HeapRel compiled.artifact) compiled input init ∧
      ∀ out, model.Behaves oracle compiled.artifact compiled.exportSymbol init out ↔
        out = .terminates #[] 0 ⟨⟨init.state,result⟩,[]⟩ := by
  obtain ⟨legal, related⟩ := regularUnaryScalarInput_legal_and_relatedStart
    (slots := instanceSlots compiled.artifact) (src := src)
    compiled (hostedBackend_abi compiled (accepted_start accepted).1)
    found unary paramType regular (ClosureTables.ofModule compiled.artifact.symbolic)
  have mem : decl ∈ mod.program.decls := by
    simpa [Program.findDecl?] using Array.mem_of_find?_eq_some found
  obtain ⟨_,_,code,chain⟩ := fragment _ mem
  obtain ⟨_,empty,resolved⟩ := fragment.compiled compiled accepted
  obtain ⟨_,result,_,_,_,_,_,runs⟩ := direct_behavior compiled accepted admissible found
    regular code chain scalar resolved (services.externals oracle) (services.trap oracle)
    (services.observe oracle) legal related
  refine ⟨concreteOfScalar value,result,legal,
    related,?_⟩
  intro out
  exact (hostedModel.behaves_empty services oracle compiled resolved empty _ out).trans (runs out)

end FirTalos.HostedSteps
