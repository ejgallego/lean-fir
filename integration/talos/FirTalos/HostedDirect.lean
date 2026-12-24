import FirTalos.HostedEntry

/-!
# Direct scalar returns through the actual hosted compiler

A direct return performs no imports, cache operations, or heap operations.
The two emitted instructions and the machine's terminal steps suffice for
any related target memory and any already installed cache snapshot.
-/

namespace FirTalos.HostedSteps

open Lean Lean.Compiler Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Simulation
open scoped Fir.LeanIR.Spec.RC
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open FirTalos.Concrete FirTalos.Correctness FirTalos.GenericTargetMachine FirTalos.Simulation
open FirTalos.HostedTrace
open private containsDirectSelfTailCall instructionContainsDirectSelfTailCall
  from Fir.Wasm.Emit.TailCall
open private return_source return_adapted execute_return from FirTalos.HostedReturn

variable {mod : Spec.Module} {entry : Name} {entries : Array Name} {decl : Spec.Decl}
  {x : FVarId} {t : ScalarType} {input : SourceInput} {init : TargetInit}
  {oracle : Spec.ExternalOracle .bits32} {tables : ClosureTables}
  {hosts : FirTalos.Concrete.ResolvedHosts} {externals : ConcreteExternalImpl}
  {trap : Nat → Wasm.Store Host → HostedOutcome} {observe : ConcreteExternalEvent → Observed}
  {behavior : HostedOutcome} {target : AdaptedModule} {f : Wasm.Function}
  {store : Wasm.Store Host} {fn : Fir.Wasm.Function}

private theorem no_self {fn : Fir.Wasm.Function} (code : fn.body = [.localGet x, .ret]) :
    (Fir.Wasm.Emit.TailCall.rewriteFunction fn).1 = fn := by
  have absent : containsDirectSelfTailCall fn fn.body = false := by
    rw [code]
    rfl
  simp only [Fir.Wasm.Emit.TailCall.rewriteFunction, absent, Bool.not_false, ↓reduceIte]

/-- Successful compilation gives the original function unchanged across
both tail-call rewriting and cache routing. -/
theorem direct_lowered
    (art : CompiledArtifact FirTalos.hostedBackend mod.program entries entry)
    (accepted : Accepted mod entry)
    (found : mod.program.findDecl? entry = some decl)
    (isReturn : decl.value = .code (.return x))
    (free : entry ∉ cachedDeclarationNames mod.program) :
    lowerDecl mod.program (cachedDeclarationNames mod.program) decl =
      .ok (some art.exportSymbol.symbolicFunction) := by
  obtain ⟨_,d,raw,lookup,lowered,body⟩ :=
    hostedCompiled_origin art (accepted_start accepted).1
  rw [found] at lookup
  cases lookup
  obtain ⟨_,_,_,_,_,_,_,code⟩ := Coverage.lowerDecl_return_success_instructions isReturn lowered
  rw [body free, no_self code]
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
    (isReturn : decl.value = .code (.return x))
    (scalar : ImpureType.ofExpr? decl.type = some (.scalar t))
    (free : entry ∉ cachedDeclarationNames mod.program)
    (translated : FirTalos.function art.artifact.symbolic art.exportSymbol.symbolicFunction = .ok f)
    (args : TraceRel (SpecValueRel am) init.args input.args)
    (externals : ConcreteExternalImpl) (hosts : FirTalos.Concrete.ResolvedHosts)
    (trap : Nat → Wasm.Store Host → HostedOutcome) :
    ∃ v c, Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
        (Spec.start mod entry input.args input.rt) 3 = .inr ⟨.ret v, [], input.rt⟩ ∧
      v.loc? = none ∧ SpecValueRel am c v ∧
      atTime (localStepper art.artifact init hosts trap)
        (entryFrame (entryStore art.artifact init externals) f init) 4 =
        .inl (.terminates #[] init.world ⟨init.state,c⟩) := by
  obtain ⟨d,lookup,inputs⟩ := entryArgs.params
  rw [found] at lookup
  cases lookup
  obtain ⟨ty,result,entered⟩ :=
    regular_start (oracle := oracle) accepted found regular isReturn inputs
  rw [scalar] at result
  cases result
  obtain ⟨kept,v,step,immediate⟩ := scalar_return evidence entered rfl (t := t) rfl
  obtain ⟨value,read,eq⟩ := return_source rfl kept step
  cases eq
  have lower := direct_lowered art accepted found isReturn free
  have unique := checkedModule_declarationParams_nodup (accepted_start accepted).1 found
  obtain ⟨rows,_,added,_,_,params,_,body⟩ :=
    Coverage.lowerDecl_return_success_instructions isReturn lower
  have order : art.exportSymbol.symbolicFunction.params.toList.map Prod.fst =
      decl.params.toList.map (·.fvarId) := by
    simpa [params] using parameter_order unique added
  obtain ⟨image⟩ := entry_locals (ty := .scalar t) order unique inputs args translated
  obtain ⟨c,loc,val⟩ := image.reads trivial read
  obtain ⟨i,slot,physical⟩ := image.physical loc
  refine ⟨v,c,?_,immediate,val,?_⟩
  · rw [Spec.atTime, entered]
    exact step
  · unfold FirTalos.function at translated
    cases prog : instructions art.artifact.symbolic art.exportSymbol.symbolicFunction []
        art.exportSymbol.symbolicFunction.body with
    | error => simp [prog, bind, Except.bind] at translated
    | ok code =>
      simp [prog, bind, Except.bind, pure, Except.pure] at translated
      rw [body] at prog
      rw [return_adapted prog slot] at translated
      subst f
      exact execute_return (time := 0)
        (outer := functionTerminal art.artifact.symbolic art.exportSymbol.symbolicFunction)
        (store := entryStore art.artifact init externals) (cache := fun _ => init.state.caches)
        (c := c) rfl physical rfl

/-- Actual lookup and execution for a cache-preserving function. Only
the concrete function row, environment, frame and machine determine its
behavior. Source behavior and source values are absent. -/
def localBehaves (externals : ConcreteExternalImpl)
    (trap : Nat → Wasm.Store Host → HostedOutcome) (observe : ConcreteExternalEvent → Observed)
    (artifact : HostedArtifact) (symbol : HostedExport) (init : TargetInit)
    (out : TargetBehavior) : Prop :=
  ∃ hosts f behavior,
    FirTalos.Concrete.resolveHosts artifact.symbolic = .ok hosts ∧
    artifact.adapted.wasmModule.funcs[symbol.sourceIndex]? = some f ∧
    TraceRuns (localStepper artifact init hosts trap) hostedTrace hostedWorld
      (entryFrame (entryStore artifact init externals) f init) behavior ∧
    out = keepHost init (mapEvents observe behavior)

theorem localBehaves_iff_terminal
    {art : HostedArtifact} {symbol : HostedExport} {n : Nat} {out : TargetBehavior}
    (resolved : FirTalos.Concrete.resolveHosts art.symbolic = .ok hosts)
    (selected : art.adapted.wasmModule.funcs[symbol.sourceIndex]? = some f)
    (terminal : atTime (localStepper art init hosts trap)
      (entryFrame (entryStore art init externals) f init) n = .inl behavior) :
    localBehaves externals trap observe art symbol init out ↔
      out = keepHost init (mapEvents observe behavior) := by
  constructor
  · rintro ⟨hs,g,b,eq,row,run,rfl⟩
    rw [resolved] at eq
    rw [selected] at row
    cases eq
    cases row
    rw [finite_trace_unique terminal run]
  · intro eq
    exact ⟨hosts,f,behavior,resolved,selected,.finite terminal,eq⟩

variable {slots : List Name}

/-- Direct scalar executions pair every related input with one concrete
termination and the corresponding source value. No global law about other
imported calls or bound on the target cursor is used. -/
theorem direct_behavior
    (art : CompiledArtifact FirTalos.hostedBackend mod.program entries entry)
    (accepted : Accepted mod entry) (admissible : Spec.ExternalOracle.Admissible mod oracle)
    (found : mod.program.findDecl? entry = some decl)
    (regular : (mod.metaOf entry).initClass = .regular)
    (isReturn : decl.value = .code (.return x))
    (scalar : ImpureType.ofExpr? decl.type = some (.scalar t))
    (free : entry ∉ cachedDeclarationNames mod.program)
    (resolved : FirTalos.Concrete.resolveHosts art.artifact.symbolic = .ok hosts)
    (externals : ConcreteExternalImpl) (trap : Nat → Wasm.Store Host → HostedOutcome)
    (observe : ConcreteExternalEvent → Observed)
    (legal : LegalInput mod entry slots oracle (HeapRel tables) HostedAbiMatches art.abi input)
    (start : RelatedStart (HeapRel tables) art input init) :
    ∃ v c am, Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
        (Spec.start mod entry input.args input.rt) 3 = .inr ⟨.ret v, [], input.rt⟩ ∧
      v.loc? = none ∧ SpecValueRel am c v ∧
      StateRel (HeapRel tables) am input.rt init.state input.base init.hostAddrs ∧
      ∀ out, localBehaves externals trap observe art.artifact art.exportSymbol init out ↔
        out = .terminates #[] input.rt.world ⟨⟨init.state,c⟩,init.hostAddrs⟩ := by
  obtain ⟨_,_,f,selected,translated⟩ := compiled_function art
  obtain ⟨evidence⟩ := tier1Evidence_of_check (policy := Spec.stickyRcPolicy .bits32)
    accepted legal.args legal.owned admissible
  obtain ⟨world,am,related,args⟩ := start
  obtain ⟨v,c,final,immediate,val,terminal⟩ :=
    direct_execution art accepted legal.args evidence found regular isReturn scalar free
      translated args externals hosts trap
  refine ⟨v,c,am,final,immediate,val,related,?_⟩
  intro out
  rw [localBehaves_iff_terminal resolved selected terminal]
  simp [mapEvents, keepHost, world]

/-- The compiled target obligations for a regular scalar parameter return.
Every target run terminates. Zero allocation means all cursors fit and
there is no valid exhaustion cut. -/
theorem direct_artifact_refines
    (art : CompiledArtifact FirTalos.hostedBackend mod.program entries entry)
    (accepted : Accepted mod entry) (admissible : Spec.ExternalOracle.Admissible mod oracle)
    (found : mod.program.findDecl? entry = some decl)
    (regular : (mod.metaOf entry).initClass = .regular)
    (isReturn : decl.value = .code (.return x))
    (scalar : ImpureType.ofExpr? decl.type = some (.scalar t))
    (free : entry ∉ cachedDeclarationNames mod.program)
    (resolved : FirTalos.Concrete.resolveHosts art.artifact.symbolic = .ok hosts)
    (externals : ConcreteExternalImpl) (trap : Nat → Wasm.Store Host → HostedOutcome)
    (observe : ConcreteExternalEvent → Observed) (slots : List Name) (tables : ClosureTables)
    (close : ∀ (source : SourceInput) (v : Spec.Value .bits32),
      LegalInput mod entry slots oracle (HeapRel tables) HostedAbiMatches art.abi source →
      Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
        (Spec.start mod entry source.args source.rt) 3 = .inr ⟨.ret v, [], source.rt⟩ →
      v.loc? = none → Spec.Owned mod ⟨.ret v, [], source.rt⟩ [] Spec.noSlots source.base) :
    let legal := fun abi input =>
      LegalInput mod entry slots oracle (HeapRel tables) HostedAbiMatches abi input
    let target := localBehaves externals trap observe
    let cut := fun (_ : TargetInit) (_ : Array Observed) (_ : Nat) (_ : ExhaustionWitness) => False
    ArtifactRefines art Eq (ResultRel mod oracle (HeapRel tables)) cut legal
        (RelatedStart (HeapRel tables))
        (SourceBehaves mod (Spec.stickyRcPolicy .bits32) oracle entry) target ∧
      NoExhaustionWithinHeadroom art legal (RelatedStart (HeapRel tables))
        (fun _ _ => True) target ∧
      ValidCutIsReal art cut legal (RelatedStart (HeapRel tables)) target := by
  have execute := fun {src : SourceInput} {dst : TargetInit}
      (legal : LegalInput mod entry slots oracle (HeapRel tables) HostedAbiMatches art.abi src)
      (start : RelatedStart (HeapRel tables) art src dst) =>
    direct_behavior art accepted admissible found regular isReturn scalar free resolved
      externals trap observe legal start
  refine ⟨⟨?_, ?_, ?_⟩,?_,?_⟩
  · intro src legal
    exact relatedStart_exists (fun h live => HeapRel.mapped h live) art src legal
  · intro src dst legal start
    obtain ⟨_,c,_,_,_,_,_,runs⟩ := execute legal start
    exact ⟨_, (runs _).mpr rfl⟩
  · intro src dst legal start out run
    obtain ⟨v,c,am,final,immediate,val,related,runs⟩ := execute legal start
    have owned := close src v legal final immediate
    rw [(runs out).mp run]
    refine ⟨_, source_of_owned_return legal.trace final owned, ?_, rfl, ?_⟩
    · simp [publicObservedTrace, legal.trace, Spec.publicTrace, TraceRel]
    · exact ResultRel.of_owned_return (init := dst) (out := dst.state) related.host
        (fun _ _ _ a => a) related.heap related.caches legal.caches owned val
  · intro src dst legal start _ tr w e exhausted
    obtain ⟨_,_,_,_,_,_,_,runs⟩ := execute legal start
    cases (runs _).mp exhausted
  · intro src dst legal start tr w e cut
    contradiction

end FirTalos.HostedSteps
