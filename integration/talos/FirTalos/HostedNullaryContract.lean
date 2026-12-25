import FirTalos.HostedScalarNullary
import FirTalos.HostedScalarCoverage

/-!
# Ground and lazy scalar exports

The source can persist its result or save a lazy scalar on return. An entry
without a physical slot begins with a source cache miss. The target evaluates
the body and keeps its prior cache. The contract compares contents and host
roots, so the source's extra scalar cache entry does not need a target slot.
-/

namespace FirTalos.HostedSteps

open Lean Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Simulation
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open FirTalos.Concrete FirTalos.Correctness FirTalos.GenericTargetMachine
open FirTalos.HostedTrace Fir.Compiler.Primitives
open private nullary_start owned_nullary_return_frame from FirTalos.HostedScalarNullary
open private cacheDeclarations_empty from FirTalos.HostedCacheState

variable {mod : Spec.Module} {entry : Name} {entries : Array Name} {decl : Spec.Decl}
  {t : ScalarType} {input : SourceInput} {init : TargetInit} {tables : ClosureTables}
  {oracle : Spec.ExternalOracle .bits32}

private theorem persist_immediate {v : Spec.Value .bits32} (immediate : v.loc? = none)
    (h : Spec.Heap .bits32) :
    Spec.persistAt h.size h v = .ok h ∧ ∃ obs, Spec.observe h v = .ok obs := by
  cases v with
  | object o =>
    cases o with
    | heap => contradiction
    | tagged => exact ⟨by simp [Spec.persistAt], by simp [Spec.observe, Spec.observeAt]⟩
  | _ => exact ⟨by simp [Spec.persistAt], by simp [Spec.observe, Spec.observeAt]⟩

private theorem finish_nullary {v : Spec.Value .bits32} {n : Nat}
    {frames : List (Spec.Frame .bits32)}
    (fresh : input.rt.trace = #[])
    (frame : frames = [.ground] ∨ frames = [.cache entry])
    (reached : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
      (Spec.start mod entry input.args input.rt) n = .inr ⟨.ret v,frames,input.rt⟩)
    (immediate : v.loc? = none) :
    ∃ rt, rt.heap = input.rt.heap ∧ rt.world = input.rt.world ∧
      SourceBehaves mod (Spec.stickyRcPolicy .bits32) oracle entry input
        (.terminates #[] input.rt.world ⟨rt,v,.owned,input.base⟩) := by
  obtain ⟨persist, obs, seen⟩ := persist_immediate immediate input.rt.heap
  have pop : ∃ rt : Spec.Runtime .bits32, rt.heap = input.rt.heap ∧
      rt.world = input.rt.world ∧ rt.trace = #[] ∧
      Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
        (Spec.start mod entry input.args input.rt) (n+1) = .inr ⟨.ret v,[],rt⟩ := by
    rw [Spec.atTime, reached]
    rcases frame with rfl | rfl
    · refine ⟨input.rt, rfl, rfl, fresh, ?_⟩
      simp [Spec.step, Spec.advance, persist, bind, Except.bind, pure, Except.pure]
    · refine ⟨{ input.rt with globals := (entry,v) :: input.rt.globals },rfl,rfl,fresh,?_⟩
      simp [Spec.step, Spec.advance, Spec.cache, persist, bind, Except.bind, pure, Except.pure]
  obtain ⟨rt, heap, world, trace, after⟩ := pop
  have done : Spec.step mod (Spec.stickyRcPolicy .bits32) oracle ⟨.ret v,[],rt⟩ =
      .inl (.terminates #[] input.rt.world obs) := by
    simp [Spec.step, Spec.advance, trace, world, heap, seen, bind, Except.bind, pure, Except.pure]
  refine ⟨rt, heap, world, fresh, .terminates #[] input.rt.world obs,
    .finite (n := n+1+1) (by rw [Spec.atTime, after]; exact done),
    n+1, v, .owned, rt, after, done, ?_⟩
  simp [Spec.publicTrace]

private theorem nullary_behavior
    (fragment : ScalarProgram mod.program)
    (art : CompiledArtifact FirTalos.hostedBackend mod.program entries entry)
    (accepted : Accepted mod entry) (admissible : Spec.ExternalOracle.Admissible mod oracle)
    (found : mod.program.findDecl? entry = some decl)
    (nullary : decl.params.isEmpty = true)
    (scalar : ImpureType.ofExpr? decl.type = some (.scalar t))
    (services : HostServices) (target : TargetOracle)
    (legal : LegalInput mod entry (instanceSlots art.artifact) oracle
      (HeapRel tables) HostedAbiMatches art.abi input)
    (start : RelatedStart (HeapRel tables) art input init) :
    ∃ v c rt, SourceBehaves mod (Spec.stickyRcPolicy .bits32) oracle entry input
        (.terminates #[] input.rt.world ⟨rt,v,.owned,input.base⟩) ∧
      ResultRel mod oracle (HeapRel tables) ⟨⟨init.state,c⟩,init.hostAddrs⟩
        ⟨rt,v,.owned,input.base⟩ ∧
      ∀ out, (hostedModel services).Behaves target art.artifact art.exportSymbol init out ↔
        out = .terminates #[] input.rt.world ⟨⟨init.state,c⟩,init.hostAddrs⟩ := by
  obtain ⟨_, empty, resolved⟩ := fragment.compiled art accepted
  have miss : input.rt.globals.lookup entry = none := by
    simpa [instanceSlots, cacheDeclarations_empty empty] using legal.entrySlot
  obtain ⟨_,_,f,selected,translated⟩ := compiled_function art
  obtain ⟨evidence⟩ := tier1Evidence_of_check (policy := Spec.stickyRcPolicy .bits32)
    accepted legal.args legal.owned admissible
  obtain ⟨world,am,related,args⟩ := start
  obtain ⟨d,lookup,inputs⟩ := legal.args.params
  rw [found] at lookup
  cases lookup
  have zero : decl.params = #[] := by simpa using nullary
  have argsEmpty : input.args = #[] := by
    have len := inputs.length
    simpa [zero] using len.symm
  have mem : decl ∈ mod.program.decls := by
    simpa [Program.findDecl?] using Array.mem_of_find?_eq_some found
  obtain ⟨body,count,isCode,chain⟩ := fragment decl mem
  obtain ⟨ty,result,entered⟩ :=
    nullary_start (oracle := oracle) accepted found nullary isCode argsEmpty miss
  rw [scalar] at result
  cases result
  obtain ⟨frames,frame,sourceAt⟩ : ∃ frames : List (Spec.Frame .bits32),
      (frames = [.ground] ∨ frames = [.cache entry]) ∧
      Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
        (Spec.start mod entry input.args input.rt) 2 =
          .inr ⟨.code (entryScope decl input (.scalar t)) body,frames,input.rt⟩ := by
    rcases entered with g | c
    · exact ⟨_,Or.inl rfl,g⟩
    · exact ⟨_,Or.inr rfl,c⟩
  have free : entry ∉ cachedDeclarationNames mod.program := by
    simp [fragment.no_cache (mod := mod)]
  have lower := direct_lowered art accepted found isCode chain free
  have unique := checkedModule_declarationParams_nodup (accepted_start accepted).1 found
  obtain ⟨order,compiled⟩ := regular_lower unique isCode lower
  obtain ⟨image⟩ := entry_locals (ty := .scalar t) order unique inputs args translated
  unfold FirTalos.function at translated
  cases prog : instructions art.artifact.symbolic art.exportSymbol.symbolicFunction []
      art.exportSymbol.symbolicFunction.body with
  | error => simp [prog, bind, Except.bind] at translated
  | ok code =>
    simp [prog, bind, Except.bind, pure, Except.pure] at translated
    subst f
    obtain ⟨v,c,final,immediate,val,terminal⟩ := chain.run_frame (time := 0) (ty := t)
      (outer := functionTerminal art.artifact.symbolic art.exportSymbol.symbolicFunction)
      (store := entryStore art.artifact init (services.externals target))
      (cache := fun _ => init.state.caches) (trap := services.trap target)
      (wm := art.artifact.adapted.wasmModule) (env := (⟨[]⟩ : FirTalos.Concrete.ResolvedHosts).env)
      (initial := entryFrame (entryStore art.artifact init (services.externals target))
        { params := _, results := _, locals := _, body := _ } init)
      evidence sourceAt rfl compiled prog image rfl rfl
    have owned := owned_nullary_return_frame evidence (accepted_start accepted).2
      argsEmpty found nullary frame final immediate
    obtain ⟨rt,heap,w,source⟩ := finish_nullary legal.trace frame final immediate
    refine ⟨v,c,rt,source,?_,?_⟩
    · have res := ResultRel.of_owned_return (init := init) (out := init.state)
        related.host (fun _ _ _ a => a) related.heap related.caches legal.caches owned val
      simpa only [ResultRel,heap,w] using res
    · intro out
      rw [hostedModel.behaves_empty services target art resolved empty,
        localBehaves_iff_terminal resolved selected terminal]
      simp [keepHost, filterMapEvents, entryStore, world, FirTalos.Concrete.initialStore,
        FirTalos.Concrete.initialHost]

/-- All legal calls to a nullary scalar export satisfy the hosted contract,
including lazy constants evaluated on a source cache miss. -/
theorem ScalarProgram.meetsContract_nullary
    (fragment : ScalarProgram mod.program)
    (art : CompiledArtifact FirTalos.hostedBackend mod.program entries entry)
    (accepted : Accepted mod entry) (admissible : Spec.ExternalOracle.Admissible mod oracle)
    (found : mod.program.findDecl? entry = some decl)
    (nullary : decl.params.isEmpty = true)
    (scalar : ImpureType.ofExpr? decl.type = some (.scalar t))
    (services : HostServices) (target : TargetOracle) :
    MeetsContract (hostedModel services) art oracle target := by
  let tables := ClosureTables.ofModule art.artifact.symbolic
  apply (live_meets_contract_iff (tables := tables) (hostedModel services) art rfl oracle target).mpr
  refine ⟨⟨?_, ?_, ?_⟩,?_,?_⟩
  · intro src legal
    exact relatedStart_exists (fun h live => HeapRel.mapped h live) art src legal
  · intro src dst legal start
    obtain ⟨b,exec⟩ := (hostedModel services).total target art.artifact art.exportSymbol dst
    exact ⟨_,b,exec,rfl⟩
  · intro src dst legal start out run
    obtain ⟨v,c,rt,source,rel,exactRun⟩ := nullary_behavior fragment art accepted admissible
      found nullary scalar services target legal start
    rw [(exactRun out).mp run]
    exact ⟨_,source,by simp [TraceRel],rfl,rel⟩
  · intro src dst legal start _ tr w e exhausted
    obtain ⟨_,_,_,_,_,exactRun⟩ := nullary_behavior fragment art accepted admissible
      found nullary scalar services target legal start
    cases (exactRun _).mp exhausted
  · intro src dst legal start tr w e cut
    exact hostedModel.cut_real cut

/-- Without a scheduled initializer, a non-nullary declaration has the
regular entry convention. -/
theorem regular_of_nonempty_params (accepted : Accepted mod entry)
    (found : mod.program.findDecl? entry = some decl)
    (nonempty : decl.params.isEmpty = false) :
    (mod.metaOf entry).initClass = .regular := by
  obtain ⟨checked, noInit⟩ := accepted_start accepted
  have mem : decl ∈ mod.program.decls := by
    simpa [Program.findDecl?] using Array.mem_of_find?_eq_some found
  have name : decl.name = entry := by
    simpa [Program.findDecl?] using Array.find?_some found
  have valid := (Spec.checkModule_sound checked).metadata decl mem
  unfold Spec.Module.validDecl at valid
  rw [name] at valid
  cases cls : (mod.metaOf entry).initClass with
  | regular => rfl
  | ioInit =>
      simp only [Id.run, cls, noInit] at valid
      split_ifs at valid
      cases init : (mod.metaOf entry).initializer? with
      | none => simp [init] at valid
      | some f => cases initDecl : mod.program.findDecl? f <;> simp [init, initDecl] at valid
  | initEffect | moduleInit => simp_all [Id.run]
  | simpleGround | closedLazy =>
    simp only [Id.run, cls, noInit, nonempty, Bool.false_and] at valid
    split_ifs at valid

/-- A scalar result suffices for arbitrary accepted entry arities, including
ground and lazy exports. The artifact is chosen before services and oracles. -/
theorem ScalarProgram.compile_meetsContract_anyArity {t : ScalarType}
    (fragment : ScalarProgram mod.program) (accepted : Accepted mod entry)
    (supported : FirTalos.hostedBackend.Supported mod.program entries) (member : entry ∈ entries)
    (found : mod.program.findDecl? entry = some decl)
    (scalar : ImpureType.ofExpr? decl.type = some (.scalar t)) :
    ∃ art : CompiledArtifact FirTalos.hostedBackend mod.program entries entry,
      ∀ services : HostServices, PublicImported mod ((hostedModel services).imports art.artifact) ∧
        ∀ src, Spec.ExternalOracle.Admissible mod src → ∀ oracle,
          MeetsContract (hostedModel services) art src oracle := by
  obtain ⟨art⟩ := fragment.covers accepted supported member
  refine ⟨art, fun services => ⟨?_, ?_⟩⟩
  · intro external present attr eq
    obtain ⟨_, _, ret, _⟩ := fragment _ present
    rw [ret] at eq
    contradiction
  · intro src admissible oracle
    cases empty : decl.params.isEmpty with
    | true =>
      exact fragment.meetsContract_nullary art accepted admissible found empty scalar services oracle
    | false =>
      exact fragment.meetsContract art accepted admissible found
        (regular_of_nonempty_params accepted found empty) scalar services oracle

end FirTalos.HostedSteps
