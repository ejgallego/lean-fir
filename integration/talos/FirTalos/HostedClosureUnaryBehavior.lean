import FirTalos.HostedClosureUnaryOwnership

/-!
# From a compiled unary closure application to hosted behaviors

The static requirements below are facts about the actual adapted export,
its call indices, its closure tables and its resolved runtime imports.
They never refer to the outcome of a source or target execution.
-/

namespace FirTalos.HostedSteps

open Lean Lean.Compiler Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Simulation
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open FirTalos.Concrete FirTalos.Correctness FirTalos.GenericTargetMachine FirTalos.Simulation
open FirTalos.HostedTrace


open Fir.Compiler.Primitives

namespace UnaryClosure
variable {mod : Spec.Module} {entries : Array Name} {entry f : Name} {arity : Nat}
  {art : CompiledArtifact FirTalos.hostedBackend mod.program entries entry}
  {input : SourceInput} {init : TargetInit} {x : Spec.Value .bits32}
  {oracle : Spec.ExternalOracle .bits32} {decl : Spec.Decl} {p : Spec.Param}

/-- The boxed callee is the first candidate for the application. The
remaining candidate chain can contain any number of other declarations. -/
structure Routed (art : CompiledArtifact FirTalos.hostedBackend mod.program entries entry)
    (f : Name) (arity : Nat) : Prop where
  empty : art.artifact.symbolic.initializers = #[]
  hosts : ∃ hosts, FirTalos.Concrete.resolveHosts art.artifact.symbolic = .ok hosts
  shape : (f,#[]) ∈ moduleClosures art.artifact.symbolic
  code : ∃ fn makeId matchId invoke otherwise,
    art.artifact.adapted.wasmModule.funcs[art.exportSymbol.sourceIndex]? = some fn ∧
    fn.locals = [.i32,.i32] ∧
    fn.body = dispatch makeId matchId invoke otherwise ∧
    callIndex? art.artifact.symbolic
      (.runtime (.partialApply f arity 0 #[] .object)) = some makeId ∧
    callIndex? art.artifact.symbolic (.runtime (.closureMatches f arity 0)) = some matchId ∧
    SelectedCall art.artifact.symbolic art.artifact.adapted.wasmModule f arity invoke

private theorem argument_word {m : AddrMap}
    (args : input.args = #[x]) (typed : x.matchesType .tobject = true)
    (related : TraceRel (SpecValueRel m) init.args input.args) :
    ∃ arg, init.args = #[.word32 arg] ∧ SpecObjectRel m arg x := by
  rw [args] at related
  have size : init.args.size = 1 := related.1
  have singleton : init.args = #[init.args[0]'(by omega)] := by
    apply Array.ext size
    intro i hi _
    have : i = 0 := by omega
    subst i
    rfl
  obtain ⟨c,args'⟩ : ∃ c, init.args = #[c] := ⟨_,singleton⟩
  rw [args'] at related
  have val : SpecValueRel m c x := related.2 0 (by simp) (by simp)
  cases val <;> first
    | exact ⟨_,args',.heap _ _ (by assumption) (by assumption)⟩
    | exact ⟨_,args',.tagged _ _⟩
    | exact ⟨_,args',.erased⟩
    | contradiction

theorem Routed.behavior
    (route : Routed art f arity) (pos : 0 < arity) (fits : arity < UInt32.size)
    (args : input.args = #[x]) (typed : x.matchesType .tobject = true)
    (services : HostServices) (tgt : TargetOracle)
    (start : RelatedStart (HeapRel (.ofModule art.artifact.symbolic)) art input init) :
    let ret := result input.rt.heap f arity x
    (∃ m m' mem c,
      StateRel (HeapRel (.ofModule art.artifact.symbolic)) m input.rt init.state
        input.base init.hostAddrs ∧
      m.Extends m' ∧ HeapRel (.ofModule art.artifact.symbolic) ret.1 mem m' ∧
      SpecValueRel m' c ret.2 ∧
      ∀ out, (hostedModel services).Behaves tgt art.artifact art.exportSymbol init out ↔
        out = .terminates #[] input.rt.world ⟨⟨⟨mem,init.state.caches⟩,c⟩,init.hostAddrs⟩) ∨
    (∃ e, (WithinCharge init.state.mem input.rt.heap → floorBytes < heapBytes ret.1) ∧
      (hostedModel services).ValidCut tgt art.artifact art.exportSymbol init
        #[] input.rt.world e ∧
      ∀ out, (hostedModel services).Behaves tgt art.artifact art.exportSymbol init out ↔
        out = .exhausted #[] input.rt.world e) := by
  dsimp only
  obtain ⟨empty,⟨hosts,resolved⟩,shape,fn,makeId,matchId,invoke,otherwise,
    selected,locals,body,makeAt,matchAt,call⟩ := route
  obtain ⟨world,m,related,values⟩ := start
  obtain ⟨arg,initial,val⟩ := argument_word args typed values
  let store := entryStore art.artifact init (services.externals tgt)
  have atEntry : entryFrame store fn init = ⟨store,.running (initialLocals arg)
      (dispatch makeId matchId invoke otherwise),[]⟩ := by
    simp only [entryFrame,entryLocals,Wasm.Function.toLocals,initial,locals,body]
    rfl
  have image : HeapRel (.ofModule art.artifact.symbolic) input.rt.heap store.host.runtime.heap m :=
    related.heap
  rcases run art.artifact.adaptedFromSource resolved makeAt matchAt call rfl rfl rfl image
      shape pos fits val atEntry (services.trap tgt) init.state.caches with
      ⟨m',mem,c,n,ext,heap,out,done⟩ | ⟨bytes,⟨e,cut,classify,live,stop,lack⟩,charge⟩
  · refine .inl ⟨m,m',mem,c,related,ext,heap,out,?_⟩
    intro b
    rw [hostedModel.behaves_empty services tgt art resolved empty,
      localBehaves_iff_terminal resolved selected done]
    simp [mapEvents,keepHost,store,entryStore,world,initialStore,initialHost]
  · have now : store.host.runtime.world = input.rt.world := world
    rw [now] at classify stop
    refine .inr ⟨e,?_,?_,?_⟩
    · intro within
      change wordModulus < init.state.mem.heapCursor + bytes at lack
      have margin : heapBase + floorBytes ≤ wordModulus := by decide
      unfold WithinCharge at within
      omega
    · refine ⟨by simp [initializeInstance_empty empty,entryStore,initialStore,initialHost],?_,?_⟩
      · intro hosts' fn' res sel
        rw [resolved] at res
        cases res
        rw [selected] at sel
        cases sel
        rw [initializeInstance_empty empty,readInstance_empty empty]
        exact ⟨_,live⟩
      · rw [initializeInstance_empty empty]
        exact ⟨hosts,fn,#[],resolved,selected,cut,classify,by simp⟩
    · intro b
      rw [hostedModel.behaves_empty services tgt art resolved empty,
        localBehaves_iff_terminal resolved selected stop]
      simp [mapEvents,keepHost]

private theorem entryArgument
    (found : mod.program.findDecl? entry = some decl)
    (unary : decl.params = #[p]) (ty : ImpureType.ofExpr? p.type = some .tobject)
    (given : Spec.EntryArgs mod entry input.args input.base) :
    ∃ x, input.args = #[x] ∧ Spec.RC.HasType x .tobject := by
  obtain ⟨d,lookup,values⟩ := given.params
  rw [found] at lookup
  cases lookup
  have size : input.args.size = 1 := by simpa [unary] using values.length.symm
  let x := input.args[0]'(by omega)
  have args : input.args = #[x] := by
    apply Array.ext size
    intro i hi _
    have : i = 0 := by omega
    subst i
    rfl
  rw [unary,args] at values
  change Spec.RC.Inputs [p] [x] at values
  cases values with
  | cons repr val _ =>
    rw [ty] at repr
    cases repr
    exact ⟨x,args,val⟩

/-- Combine a source computation independent of the external oracle with
the resolved target path. The source obligation concerns only the small
step evaluator on one argument. The proof derives final ownership and
rules out either allocation cut within the contract's headroom. -/
theorem Routed.of_source
    (route : Routed art f arity)
    (found : mod.program.findDecl? entry = some decl)
    (unary : decl.params = #[p]) (ty : ImpureType.ofExpr? p.type = some .tobject)
    (own : p.borrow = false) (pos : 0 < arity) (fits : arity < UInt32.size)
    (formed : ∀ x : Spec.Value .bits32, Spec.RC.HasType x .tobject → 1 < arity →
      Spec.ObjectWF mod (.closure f arity #[x]))
    (exec : ∀ (x : Spec.Value .bits32), Spec.RC.HasType x .tobject →
      ∀ (rt : Spec.Runtime .bits32) (src : Spec.ExternalOracle .bits32),
      let ret := result rt.heap f arity x
      ∃ n, Spec.atTime mod (Spec.stickyRcPolicy .bits32) src
        (Spec.start mod entry #[x] rt) n =
          .inr ⟨.ret ret.2,[],{rt with heap := ret.1}⟩)
    (services : HostServices) (tgt : TargetOracle) :
    MeetsContract (hostedModel services) art oracle tgt := by
  let tables := ClosureTables.ofModule art.artifact.symbolic
  apply (live_meets_contract_iff (tables := tables) (hostedModel services) art rfl oracle tgt).mpr
  refine ⟨⟨?_,?_,?_⟩,?_,?_⟩
  · intro src legal
    exact relatedStart_exists (fun h live => HeapRel.mapped h live) art src legal
  · intro src dst legal start
    obtain ⟨b,runs⟩ := (hostedModel services).total tgt art.artifact art.exportSymbol dst
    exact ⟨_,b,runs,rfl⟩
  · intro src dst legal start out runs
    obtain ⟨v,args,typed⟩ := entryArgument (input := src) found unary ty legal.args
    obtain ⟨n,final⟩ := exec v typed src.rt oracle
    rw [← args] at final
    have owned := resultOwned found unary own args legal.owned (formed v typed)
    have source := source_of_owned_return legal.trace final owned
    have observed : publicObservedTrace mod src.rt.trace = #[] := by
      simp [legal.trace,publicObservedTrace,Spec.publicTrace]
    simp only [observed] at source
    rcases route.behavior pos fits args typed.matches services tgt start with
        ⟨m,m',mem,c,related,ext,heap,val,unique⟩ | ⟨e,_,valid,unique⟩
    · rw [(unique out).mp runs]
      refine ⟨_,source,by simp [TraceRel],rfl,?_⟩
      have caches : CachesRel m' src.rt.globals dst.state.caches := by
        refine ⟨related.caches.1,?_⟩
        intro i left right
        obtain ⟨name,value⟩ := related.caches.2 i left right
        exact ⟨name,value.mono ext⟩
      exact ResultRel.of_owned_return (init := dst) (out := ⟨mem,dst.state.caches⟩)
        related.host (fun _ _ _ addr => ext _ _ addr) heap caches
        (resultGenuine (f := f) (arity := arity) (x := v) legal.owned legal.caches) owned val
    · rw [(unique out).mp runs]
      exact ⟨_,source,valid,⟨by simp,fun i hi => by simp at hi⟩,fun _ => rfl⟩
  · intro src dst legal start headroom tr world e exhausted
    obtain ⟨v,args,typed⟩ := entryArgument (input := src) found unary ty legal.args
    rcases route.behavior pos fits args typed.matches services tgt start with
        ⟨_,_,_,_,_,_,_,_,unique⟩ | ⟨_,lack,_⟩
    · cases (unique _).mp exhausted
    · obtain ⟨within,_,_,srcOracle,_,_,small⟩ := headroom
      obtain ⟨n,final⟩ := exec v typed src.rt srcOracle
      rw [← args] at final
      exact (Nat.not_le_of_lt (lack within)) (small n _ final).1
  · intro src dst legal start tr w e cut
    exact hostedModel.cut_real cut

end UnaryClosure
end FirTalos.HostedSteps
