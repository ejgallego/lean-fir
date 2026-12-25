import FirTalos.HostedClosureContract
import FirTalos.HostedClosureUnaryOwnership

/-!
# From a compiled unary closure application to hosted behaviors

The static routing requirements below are facts about the actual adapted export,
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
  uncached : cachedDeclarationNames mod.program = #[]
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

/-- The final heap and value, or an exact allocation cut beyond the
available charge. Both alternatives characterize every hosted behavior. -/
def Outcome (art : CompiledArtifact FirTalos.hostedBackend mod.program entries entry)
    (input : SourceInput) (init : TargetInit) (services : HostServices) (tgt : TargetOracle)
    (ret : Spec.Heap .bits32 × Spec.Value .bits32) : Prop :=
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
        out = .exhausted #[] input.rt.world e)

theorem outcome_of_run {hosts : FirTalos.Concrete.ResolvedHosts} {fn : Wasm.Function}
    (empty : art.artifact.symbolic.initializers = #[])
    (resolved : FirTalos.Concrete.resolveHosts art.artifact.symbolic = .ok hosts)
    (selected : art.artifact.adapted.wasmModule.funcs[art.exportSymbol.sourceIndex]? = some fn)
    (args : input.args = #[x]) (typed : x.matchesType .tobject = true)
    (services : HostServices) (tgt : TargetOracle)
    (start : RelatedStart (HeapRel (.ofModule art.artifact.symbolic)) art input init)
    {ret : Spec.Heap .bits32 × Spec.Value .bits32}
    (exec : ∀ (m : AddrMap) (arg : Word32), init.args = #[.word32 arg] →
      SpecObjectRel m arg x →
      let store := entryStore art.artifact init (services.externals tgt)
      let entryState := entryFrame store fn init
      let wm := art.artifact.adapted.wasmModule
      let caches := init.state.caches
      HeapRel (.ofModule art.artifact.symbolic) input.rt.heap store.host.runtime.heap m →
      (∃ m' mem c n,
        m.Extends m' ∧ HeapRel (.ofModule art.artifact.symbolic) ret.1 mem m' ∧
        SpecValueRel m' c ret.2 ∧
        atTime (returnMachine (fun _ => caches) (services.trap tgt) wm hosts.env) entryState n =
          .inl (.terminates #[] store.host.runtime.world ⟨⟨mem,caches⟩,c⟩)) ∨
      (∃ bytes, ClosureAllocationCut (fun _ => caches) (services.trap tgt) wm hosts.env
        entryState store.host.runtime.world store.host.runtime.heap.heapCursor bytes ∧
        heapBytes input.rt.heap + bytes ≤ heapBytes ret.1)) :
    Outcome art input init services tgt ret := by
  obtain ⟨world,m,related,values⟩ := start
  obtain ⟨arg,initial,val⟩ := argument_word args typed values
  let store := entryStore art.artifact init (services.externals tgt)
  rcases exec m arg initial val related.heap with
      ⟨m',mem,c,n,ext,heap,out,done⟩ | ⟨bytes,⟨e,cut,classify,live,stop,lack⟩,charge⟩
  · refine .inl ⟨m,m',mem,c,related,ext,heap,out,?_⟩
    intro b
    rw [hostedModel.behaves_empty services tgt art resolved empty,
      localBehaves_iff_terminal resolved selected done]
    simp [filterMapEvents,keepHost,entryStore,world,initialStore,initialHost]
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
      simp [filterMapEvents,keepHost]

theorem Routed.behavior
    (route : Routed art f arity) (pos : 0 < arity) (fits : arity < UInt32.size)
    (args : input.args = #[x]) (typed : x.matchesType .tobject = true)
    (services : HostServices) (tgt : TargetOracle)
    (start : RelatedStart (HeapRel (.ofModule art.artifact.symbolic)) art input init) :
    Outcome art input init services tgt (result input.rt.heap f arity x) := by
  obtain ⟨uncached,⟨hosts,resolved⟩,shape,fn,makeId,matchId,invoke,otherwise,
    selected,locals,body,makeAt,matchAt,call⟩ := route
  apply outcome_of_run (noClosureInitializers uncached art) resolved selected args typed services tgt start
  intro m arg initial val store entryState wm caches image
  have atEntry : entryState = ⟨store,.running (initialLocals arg)
      (dispatch makeId matchId invoke otherwise),[]⟩ := by
    simp only [entryState,entryFrame,entryLocals,Wasm.Function.toLocals,initial,locals,body]
    rfl
  exact run art.artifact.adaptedFromSource resolved makeAt matchAt call rfl rfl rfl image
    shape pos fits val atEntry (services.trap tgt) caches

/-- Parameter zero of a non-saturated boxed callee accepts the captured argument. -/
theorem first_slot {fDecl : Spec.Decl} {p : Spec.Param}
    (fFound : mod.program.findDecl? f = some fDecl)
    (metadata : (mod.metaOf f).boxedABI = true) (abi : Spec.boxedABI fDecl = true)
    (first : fDecl.params[0]? = some p)
    (param : ImpureType.ofExpr? p.type = some .tobject)
    (arityEq : fDecl.params.size = arity) :
    arity < UInt32.size ∧ ∀ x : Spec.Value .bits32, Spec.RC.HasType x .tobject → 1 < arity →
      Spec.ObjectWF mod (.closure f arity #[x]) := by
  constructor
  · have bound := abi
    simp only [Spec.boxedABI, Bool.and_eq_true, decide_eq_true_eq] at bound
    have size : fDecl.params.size < 65536 := bound.1.1.2
    rw [← arityEq]
    exact lt_trans size (by decide)
  intro v typed more
  have firstOne : fDecl.params.extract 0 1 = #[p] := by
    apply Array.ext
    · simp; omega
    · intro i _ hi
      have zi : i = 0 := by simp at hi; omega
      subst i
      simp only [Array.getElem_extract, Nat.zero_add, Array.getElem_singleton]
      exact (Array.getElem?_eq_some_iff.mp first).choose_spec
  have fits : Spec.RC.Inputs (fDecl.params.extract 0 1).toList (#[v]).toList := by
    rw [firstOne]
    exact .cons param typed .nil
  exact ⟨fDecl,fFound,abi,metadata,arityEq.symm,more,_,fits.bind⟩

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

/-- The source evaluator and the hosted segment compute the same
heap and return value. Ownership and cache preservation here are
properties of the calculated result, independently of evaluation. -/
theorem meetsContract_of_outcome
    (compute : Spec.Heap .bits32 → Spec.Value .bits32 → Spec.Heap .bits32 × Spec.Value .bits32)
    (found : mod.program.findDecl? entry = some decl)
    (unary : decl.params = #[p]) (ty : ImpureType.ofExpr? p.type = some .tobject)
    (services : HostServices) (tgt : TargetOracle)
    (preserves : ∀ {src : SourceInput} {x}, src.args = #[x] → Spec.RC.HasType x .tobject →
      Spec.Owned mod (Spec.start mod entry src.args src.rt) [] Spec.noSlots src.base →
      GenuineCaches mod oracle src.rt →
      let ret := compute src.rt.heap x
      Spec.Owned mod ⟨.ret ret.2,[],{src.rt with heap := ret.1}⟩ [] Spec.noSlots src.base ∧
      GenuineCaches mod oracle {src.rt with heap := ret.1})
    (exec : ∀ (x : Spec.Value .bits32), Spec.RC.HasType x .tobject →
      ∀ (rt : Spec.Runtime .bits32) (src : Spec.ExternalOracle .bits32),
      let ret := compute rt.heap x
      ∃ n, Spec.atTime mod (Spec.stickyRcPolicy .bits32) src
        (Spec.start mod entry #[x] rt) n =
          .inr ⟨.ret ret.2,[],{rt with heap := ret.1}⟩)
    (outcome : ∀ {input : SourceInput} {init : TargetInit} {x : Spec.Value .bits32},
      input.args = #[x] → x.matchesType .tobject = true →
      RelatedStart (HeapRel (.ofModule art.artifact.symbolic)) art input init →
      Outcome art input init services tgt (compute input.rt.heap x)) :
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
    obtain ⟨owned,genuine⟩ := preserves args typed legal.owned legal.caches
    have source := source_of_owned_return legal.trace final owned
    have observed : publicObservedTrace mod src.rt.trace = #[] := by
      simp [legal.trace,publicObservedTrace,Spec.publicTrace]
    simp only [observed] at source
    rcases outcome args typed.matches start with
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
        genuine owned val
    · rw [(unique out).mp runs]
      exact ⟨_,source,valid,⟨by simp,fun i hi => by simp at hi⟩,fun _ => rfl⟩
  · intro src dst legal start headroom tr world e exhausted
    obtain ⟨v,args,typed⟩ := entryArgument (input := src) found unary ty legal.args
    rcases outcome args typed.matches start with
        ⟨_,_,_,_,_,_,_,_,unique⟩ | ⟨_,lack,_⟩
    · cases (unique _).mp exhausted
    · obtain ⟨within,_,_,srcOracle,_,_,small⟩ := headroom
      obtain ⟨n,final⟩ := exec v typed src.rt srcOracle
      rw [← args] at final
      exact (Nat.not_le_of_lt (lack within)) (small.heap final)
  · intro src dst legal start tr w e cut
    exact hostedModel.cut_real cut

end UnaryClosure
end FirTalos.HostedSteps
