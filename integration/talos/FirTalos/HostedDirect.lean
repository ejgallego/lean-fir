module

public import FirTalos.HostedScalarModule
public import Fir.Compiler.CacheArity
public import Fir.Compiler.DirectResult
public import Fir.Compiler.HeapClosures

/-!
# Scalar literal bindings and returns through the hosted compiler

A scalar literal chain ending in a direct return performs no imports,
cache operations, or heap operations. This permits arbitrary related
target memory and any already installed cache snapshot.
-/

@[expose] public section

namespace FirTalos.HostedSteps

open Lean Lean.Compiler Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Simulation
open scoped Fir.LeanIR.Spec.RC
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open FirTalos.Concrete FirTalos.Correctness FirTalos.GenericTargetMachine FirTalos.Simulation
open FirTalos.HostedTrace

variable {mod : Spec.Module} {entry : Name} {entries : Array Name} {decl : Spec.Decl}
  {body : Spec.Code} {count : Nat} {t : ScalarType} {input : SourceInput} {init : TargetInit}
  {oracle : Spec.ExternalOracle .bits32} {tables : ClosureTables}
  {hosts : FirTalos.Concrete.ResolvedHosts} {externals : ConcreteExternalImpl}
  {trap : Nat → Wasm.Store Host → HostedOutcome} {observe : ConcreteExternalEvent → Option Observed}
  {behavior : HostedOutcome} {target : AdaptedModule} {f : Wasm.Function}
  {store : Wasm.Store Host} {fn : Fir.Wasm.Function}

/-- Successful compilation gives the original function unchanged across
both tail-call rewriting and cache routing. -/
theorem direct_lowered
    (art : CompiledArtifact FirTalos.hostedBackend mod.program entries entry)
    (accepted : Accepted mod entry)
    (found : mod.program.findDecl? entry = some decl)
    (isCode : decl.value = .code body) (chain : ScalarBody body count)
    (free : entry ∉ cachedDeclarationNames mod.program) :
    lowerDecl mod.program (cachedDeclarationNames mod.program) decl =
      .ok (some art.exportSymbol.symbolicFunction) := by
  obtain ⟨_,d,raw,lookup,lowered,body⟩ :=
    hostedCompiled_origin art accepted.start.1
  rw [found] at lookup
  cases lookup
  have unique := checkedModule_declarationParams_nodup accepted.start.1 found
  obtain ⟨_,compiled⟩ := regular_lower unique isCode lowered
  rw [body free, chain.unchanged compiled]
  exact lowered

/-- Reaching a terminal result already determines the entire behavior.
A global hypothesis on imported calls would be unused for direct returns. -/
theorem finite_trace_unique {σ E R : Type}
    {step : Nat → StructuredWasmState σ →
      Sum (Behavior E R ExhaustionWitness) (StructuredWasmState σ)}
    {trace : StructuredWasmState σ → Array E} {world : StructuredWasmState σ → Nat}
    {initial : StructuredWasmState σ} {n : Nat} {b c : Behavior E R ExhaustionWitness}
    (terminal : atTime step initial n = .inl b) (run : TraceRuns step trace world initial c) :
    c = b := by
  cases run with
  | @finite k _ final =>
    exact Sum.inl.inj ((stopped final (Nat.le_max_left k n)).symm.trans
      (stopped terminal (Nat.le_max_right k n)))
  | infinite path _ =>
    have here := path.atTime_eq n
    rw [terminal] at here
    contradiction

/-- No cache operation occurs in this fragment. Thread the instance's
filled slots through the return while reading heap and world from Talos. -/
def localStepper (art : HostedArtifact) (init : TargetInit)
    (hosts : FirTalos.Concrete.ResolvedHosts) (trap : Nat → Wasm.Store Host → HostedOutcome) :=
  returnMachine (fun _ => init.state.caches) trap art.adapted.wasmModule hosts.env

/-- Source startup, return, and target return. All memory cursors are allowed. -/
theorem direct_execution {am : AddrMap}
    (art : CompiledArtifact FirTalos.hostedBackend mod.program entries entry)
    (accepted : Accepted mod entry)
    (entryArgs : Spec.EntryArgs mod entry input.args input.base)
    (evidence : Tier1Evidence mod entry oracle (Spec.stickyRcPolicy .bits32)
      input.args input.base input.rt)
    (found : mod.program.findDecl? entry = some decl)
    (regular : (mod.metaOf entry).initClass = .regular)
    (isCode : decl.value = .code body) (chain : ScalarBody body count)
    (scalar : ImpureType.ofExpr? decl.type = some (.scalar t))
    (translated : FirTalos.function art.artifact.symbolic art.exportSymbol.symbolicFunction = .ok f)
    (args : TraceRel (SpecValueRel am) init.args input.args)
    (externals : ConcreteExternalImpl) (hosts : FirTalos.Concrete.ResolvedHosts)
    (trap : Nat → Wasm.Store Host → HostedOutcome) :
    ∃ v c, Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
        (Spec.start mod entry input.args input.rt) (2 + count + 1) = .inr ⟨.ret v, [], input.rt⟩ ∧
      v.loc? = none ∧ SpecValueRel am c v ∧
      atTime (localStepper art.artifact init hosts trap)
        (entryFrame (entryStore art.artifact init externals) f init) (0 + 2 * count + 4) =
        .inl (.terminates #[] init.world ⟨init.state,c⟩) := by
  obtain ⟨d,lookup,inputs⟩ := entryArgs.params
  rw [found] at lookup
  cases lookup
  obtain ⟨ty,result,entered⟩ :=
    regular_start (oracle := oracle) accepted found regular isCode inputs
  rw [scalar] at result
  cases result
  have free := CacheArity.regular_not_cached mod entry accepted.start.1 found regular
  have lower := direct_lowered art accepted found isCode chain free
  have unique := checkedModule_declarationParams_nodup accepted.start.1 found
  obtain ⟨order,compiled⟩ := regular_lower unique isCode lower
  obtain ⟨image⟩ := entry_locals (ty := .scalar t) order unique inputs args translated
  unfold FirTalos.function at translated
  cases prog : instructions art.artifact.symbolic art.exportSymbol.symbolicFunction []
      art.exportSymbol.symbolicFunction.body with
  | error => simp [prog, bind, Except.bind] at translated
  | ok code =>
    simp [prog, bind, Except.bind, pure, Except.pure] at translated
    subst f
    exact chain.run (time := 0) (ty := t)
      (outer := functionTerminal art.artifact.symbolic art.exportSymbol.symbolicFunction)
      (store := entryStore art.artifact init externals) (cache := fun _ => init.state.caches)
      evidence entered rfl compiled prog image rfl rfl

/-- Actual lookup and execution for a cache-preserving function. Only
the concrete function row, environment, frame and machine determine its
behavior. Source behavior and source values are absent. -/
def localBehaves (externals : ConcreteExternalImpl)
    (trap : Nat → Wasm.Store Host → HostedOutcome) (observe : ConcreteExternalEvent → Option Observed)
    (artifact : HostedArtifact) (symbol : HostedExport) (init : TargetInit)
    (out : TargetBehavior) : Prop :=
  ∃ hosts f behavior,
    FirTalos.Concrete.resolveHosts artifact.symbolic = .ok hosts ∧
    artifact.adapted.wasmModule.funcs[symbol.sourceIndex]? = some f ∧
    TraceRuns (localStepper artifact init hosts trap) hostedTrace hostedWorld
      (entryFrame (entryStore artifact init externals) f init) behavior ∧
    out = keepHost init (filterMapEvents observe init.world behavior)

theorem localBehaves_iff_terminal
    {art : HostedArtifact} {symbol : HostedExport} {n : Nat} {out : TargetBehavior}
    (resolved : FirTalos.Concrete.resolveHosts art.symbolic = .ok hosts)
    (selected : art.adapted.wasmModule.funcs[symbol.sourceIndex]? = some f)
    (terminal : atTime (localStepper art init hosts trap)
      (entryFrame (entryStore art init externals) f init) n = .inl behavior) :
    localBehaves externals trap observe art symbol init out ↔
      out = keepHost init (filterMapEvents observe init.world behavior) := by
  constructor
  · rintro ⟨hs,g,b,eq,row,run,rfl⟩
    rw [resolved] at eq
    rw [selected] at row
    cases eq
    cases row
    rw [finite_trace_unique terminal run]
  · intro eq
    exact ⟨hosts,f,behavior,resolved,selected,.finite terminal,eq⟩

/-- A cut starts from this export's actual entry frame, follows the
structured reduction relation for the witness's exact step count and
traps on a real import. Its observation comes from the resulting store. -/
def cutAtIn (reuse : FirTalos.Concrete.Hosting)
    (trap : Nat → Wasm.Store Host → HostedOutcome) (observe : ConcreteExternalEvent → Option Observed)
    (art : HostedArtifact) (symbol : HostedExport) (init : TargetInit)
    (store : Wasm.Store Host) (trace : Array Observed) (world : Nat) (witness : ExhaustionWitness) : Prop :=
  ∃ (hosts : FirTalos.Concrete.ResolvedHosts) (f : Wasm.Function)
    (raw : Array ConcreteExternalEvent),
    FirTalos.Concrete.resolveHostsIn reuse art.symbolic = .ok hosts ∧
    art.adapted.wasmModule.funcs[symbol.sourceIndex]? = some f ∧
    ∃ cut : ValidCut (classifyHeapTrap (viewEvents id) trap) art.adapted.wasmModule
        hosts.env (entryFrame store f init) witness.stepIndex,
      classifyHeapTrap (viewEvents id) trap witness.stepIndex cut.trapStore =
        .exhausted raw world witness ∧ raw.filterMap observe = trace

@[inherit_doc cutAtIn] abbrev cutAt := @cutAtIn .frontier

/-- The same cut for a call with no cache effects. -/
abbrev localCut (externals : ConcreteExternalImpl)
    (trap : Nat → Wasm.Store Host → HostedOutcome) (observe : ConcreteExternalEvent → Option Observed)
    (art : HostedArtifact) (symbol : HostedExport) (init : TargetInit) :=
  cutAt trap observe art symbol init (entryStore art init externals)

/-- Following the independent structured prefix either reaches the failed
import or detects an earlier unsupported step of the hosted machine. -/
theorem localCut.outcome
    {art : HostedArtifact} {symbol : HostedExport} {trace : Array Observed}
    {world : Nat} {witness : ExhaustionWitness}
    (cut : localCut externals trap observe art symbol init trace world witness) :
    localBehaves externals trap observe art symbol init (.exhausted trace world witness) ∨
    ∃ t, localBehaves externals trap observe art symbol init (.goesWrong t) := by
  obtain ⟨hosts, f, raw, resolved, selected, edge, classified, rfl⟩ := cut
  let start := entryFrame (entryStore art init externals) f init
  let step := localStepper art init hosts trap
  rcases followWithTerminal hostedAtomic (fun s => s.host.runtime.trace)
      (readReturn (fun _ => init.state.caches)) (classifyHeapTrap (viewEvents id) trap)
      (completeWithTerminal _ _ _ _) edge.path with reached | ⟨t, wrong⟩
  · have terminal : atTime step start (witness.stepIndex + 1) =
        .inl (.exhausted raw world witness) := by
      change atTime step start witness.stepIndex = .inr edge.state at reached
      rw [atTime_succ, reached]
      simp [step, localStepper, returnMachine, targetStepWithTerminal, edge.control,
        edge.imported, edge.failed, classified]
    exact .inl ⟨hosts, f, _, resolved, selected, .finite terminal, rfl⟩
  · exact .inr ⟨_, hosts, f, _, resolved, selected, .finite wrong, rfl⟩

variable {slots : List Name}

/-- Direct scalar executions pair every related input with one concrete
termination and the corresponding source value. No global law about other
imported calls or bound on the target cursor is used. -/
theorem direct_behavior
    (art : CompiledArtifact FirTalos.hostedBackend mod.program entries entry)
    (accepted : Accepted mod entry) (admissible : Spec.ExternalOracle.Admissible mod oracle)
    (found : mod.program.findDecl? entry = some decl)
    (regular : (mod.metaOf entry).initClass = .regular)
    (isCode : decl.value = .code body) (chain : ScalarBody body count)
    (scalar : ImpureType.ofExpr? decl.type = some (.scalar t))
    (resolved : FirTalos.Concrete.resolveHosts art.artifact.symbolic = .ok hosts)
    (externals : ConcreteExternalImpl) (trap : Nat → Wasm.Store Host → HostedOutcome)
    (observe : ConcreteExternalEvent → Option Observed)
    (legal : LegalInput mod entry slots oracle (HeapRel tables) HostedAbiMatches art.abi input)
    (start : RelatedStart (HeapRel tables) art input init) :
    ∃ v c am, Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
        (Spec.start mod entry input.args input.rt) (2 + count + 1) = .inr ⟨.ret v, [], input.rt⟩ ∧
      v.loc? = none ∧ SpecValueRel am c v ∧
      StateRel (HeapRel tables) am input.rt init.state input.base init.hostAddrs ∧
      ∀ out, localBehaves externals trap observe art.artifact art.exportSymbol init out ↔
        out = .terminates #[] input.rt.world ⟨⟨init.state,c⟩,init.hostAddrs⟩ := by
  obtain ⟨_,_,f,selected,translated⟩ := compiled_function art
  obtain ⟨evidence⟩ := tier1Evidence_of_check (policy := Spec.stickyRcPolicy .bits32)
    accepted.1 legal.args legal.owned admissible
  obtain ⟨world,am,related,args⟩ := start
  obtain ⟨v,c,final,immediate,val,terminal⟩ :=
    direct_execution art accepted legal.args evidence found regular isCode chain scalar
      translated args externals hosts trap
  refine ⟨v,c,am,final,immediate,val,related,?_⟩
  intro out
  rw [localBehaves_iff_terminal resolved selected terminal]
  simp [filterMapEvents, keepHost, world]

/-- The compiled target obligations for a regular scalar literal chain.
Every target run terminates. Zero allocation means all cursors fit and
there is no valid exhaustion cut. -/
theorem direct_artifact_refines
    (art : CompiledArtifact FirTalos.hostedBackend mod.program entries entry)
    (accepted : Accepted mod entry) (admissible : Spec.ExternalOracle.Admissible mod oracle)
    (found : mod.program.findDecl? entry = some decl)
    (regular : (mod.metaOf entry).initClass = .regular)
    (isCode : decl.value = .code body) (chain : ScalarBody body count)
    (scalar : ImpureType.ofExpr? decl.type = some (.scalar t))
    (resolved : FirTalos.Concrete.resolveHosts art.artifact.symbolic = .ok hosts)
    (externals : ConcreteExternalImpl) (trap : Nat → Wasm.Store Host → HostedOutcome)
    (observe : ConcreteExternalEvent → Option Observed) (slots : List Name) (tables : ClosureTables) :
    let legal := fun abi input =>
      LegalInput mod entry slots oracle (HeapRel tables) HostedAbiMatches abi input
    let target := localBehaves externals trap observe
    let cut := localCut externals trap observe art.artifact art.exportSymbol
    ArtifactRefines art Eq (ResultRel mod oracle (HeapRel tables)) cut legal
        (RelatedStart (HeapRel tables))
        (SourceBehaves mod (Spec.stickyRcPolicy .bits32) oracle entry) target ∧
      NoExhaustionWithinHeadroom art legal (RelatedStart (HeapRel tables))
        (fun _ _ => True) target ∧
      ValidCutIsReal art cut legal (RelatedStart (HeapRel tables)) target := by
  have execute := fun {src : SourceInput} {dst : TargetInit}
      (legal : LegalInput mod entry slots oracle (HeapRel tables) HostedAbiMatches art.abi src)
      (start : RelatedStart (HeapRel tables) art src dst) =>
    direct_behavior art accepted admissible found regular isCode chain scalar resolved
      externals trap observe legal start
  refine ⟨⟨?_, ?_, ?_⟩,?_,?_⟩
  · intro src legal
    exact relatedStart_exists (fun h live => HeapRel.mapped h live) art src legal
  · intro src dst legal start
    obtain ⟨_,c,_,_,_,_,_,runs⟩ := execute legal start
    exact ⟨_, (runs _).mpr rfl⟩
  · intro src dst legal start out run
    obtain ⟨v,c,am,final,immediate,val,related,runs⟩ := execute legal start
    obtain ⟨evidence⟩ := tier1Evidence_of_check (policy := Spec.stickyRcPolicy .bits32)
      accepted.1 legal.args legal.owned admissible
    have owned := owned_scalar_return evidence final rfl immediate
    rw [(runs out).mp run]
    refine ⟨_, source_of_owned_return legal.trace final owned, ?_, rfl, ?_⟩
    · simp [publicObservedTrace, legal.trace, Spec.publicTrace, TraceRel]
    · exact ResultRel.of_owned_return (init := dst) (out := dst.state) related.host
        (fun _ _ _ a => a) related.heap related.caches legal.caches owned val
  · intro src dst legal start _ tr w e exhausted
    obtain ⟨_,_,_,_,_,_,_,runs⟩ := execute legal start
    cases (runs _).mp exhausted
  · intro src dst legal start tr w e cut
    rcases localCut.outcome cut with exhausted | ⟨t, wrong⟩
    · exact exhausted
    · obtain ⟨_,_,_,_,_,_,_,runs⟩ := execute legal start
      cases (runs _).mp wrong

/-- The three fixed-artifact clauses for the scalar fragment. All imports
and initializers are computed by the compiler. The conclusion uses the
artifact's closure table and cache declarations and includes every legal
input, every related start, and every execution of the exported row. -/
theorem ScalarProgram.refines
    (fragment : ScalarProgram mod.program)
    (art : CompiledArtifact FirTalos.hostedBackend mod.program entries entry)
    (accepted : Accepted mod entry) (admissible : Spec.ExternalOracle.Admissible mod oracle)
    (found : mod.program.findDecl? entry = some decl)
    (regular : (mod.metaOf entry).initClass = .regular)
    (scalar : ImpureType.ofExpr? decl.type = some (.scalar t))
    (externals : ConcreteExternalImpl) (trap : Nat → Wasm.Store Host → HostedOutcome)
    (observe : ConcreteExternalEvent → Option Observed) :
    let heap := HeapRel (ClosureTables.ofModule art.artifact.symbolic)
    let slots := (cacheDeclarations art.artifact.symbolic).map Prod.fst
    let legal := LegalInput mod entry slots oracle heap HostedAbiMatches
    let target := localBehaves externals trap observe
    let cut := localCut externals trap observe art.artifact art.exportSymbol
    ArtifactRefines art Eq (ResultRel mod oracle heap) cut legal (RelatedStart heap)
        (SourceBehaves mod (Spec.stickyRcPolicy .bits32) oracle entry) target ∧
      NoExhaustionWithinHeadroom art legal (RelatedStart heap) (fun _ _ => True) target ∧
      ValidCutIsReal art cut legal (RelatedStart heap) target := by
  have mem : decl ∈ mod.program.decls := by
    simpa [Program.findDecl?] using Array.mem_of_find?_eq_some found
  obtain ⟨body,count,code,chain⟩ := fragment decl mem
  obtain ⟨_, hosts, resolved⟩ := fragment.compiled art accepted
  exact direct_artifact_refines art accepted admissible found regular code chain scalar
    resolved externals trap observe _ _

end FirTalos.HostedSteps
