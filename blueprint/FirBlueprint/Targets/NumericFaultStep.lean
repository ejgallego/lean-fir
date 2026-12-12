import FirBlueprint.Targets.NumericFaultPath

/-! The installed numeric table reports an allocation fault when the actual request cannot fit. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts FirBlueprint.Targets.ExternalSite

open FirBlueprint.Targets.NumericBody FirBlueprint.Targets.Rooted

namespace FirBlueprint.Targets.NumericFault

variable {ctx : Fir.Wasm.Context} {program : Fir.LeanIR.ImpureProgram}
  {name : Name} {xs : Array (LCNF.Arg .impure)} {callee : LCNF.Decl .impure}
  {decl : LCNF.LetDecl .impure} {code tail : LCNF.Code .impure}
  {s t : MachineState} {impl : ExternalImpl} {obs : Observation} {v : Value}
  {rt : RuntimeState} {env : Env} {id : FVarId} {n : Nat}
  {sym : Fir.Wasm.Module} {fn : Fir.Wasm.Function} {target : FirTalos.AdaptedModule}
  {hosts : ResolvedHosts} {after : RuntimeState}
  {st last : Wasm.Store Host} {w : RefinementWitness} {ls : Wasm.Locals}
  {m : Wasm.Module} {host : Wasm.HostEnv Host} {msg : String}
  {p q : StructuredWasmState Host} {reserve : Nat}

variable {req : ExternalRequest} {creq : ConcreteExternalRequest}
  {c : ConcreteRuntimeState} {sh : PureExternalResultShape}

theorem addition {a b : Nat} (rel : ConcreteRuntimeRel c w rt)
    (matchReq : ConcreteExternalRequestRel w creq req) (inputs : NatAddInputs req rt a b)
    (ok : c.heap.AddressSpaceBudget 0)
    (short : ¬ c.heap.AddressSpaceBudget (naturalAllocationBytes (a+b))) :
    NatFragment.Provider.handler.call creq c =
      .error (.target (NatAddRun.failedRequest c.heap (a+b))) := by
  have related := NatFragment.Provider.normalized matchReq inputs
  obtain ⟨name,x,y,args,u,v⟩ := inputs
  have size : creq.args.toList.length = 2 := by simp [matchReq.argsSize,args]
  obtain ⟨l,r,lanes⟩ : ∃ l r, creq.args.toList = [l,r] :=
    ⟨_,_,List.eq_getElem_of_length_eq_two _ size⟩
  have arr : creq.args = #[l,r] := by simpa using congrArg List.toArray lanes
  have left := related.arguments 0 .tobject l x rfl
    (by simp [NatFragment.Provider.normalize,arr]) (by simp [args])
  have right := related.arguments 1 .tobject r y rfl
    (by simp [NatFragment.Provider.normalize,arr]) (by simp [args])
  have failure := NatAddRun.exhausted rel.heap.frontier ok short
  simp [NatFragment.Provider.handler,NatFragment.Provider.normalize,natAddProvider,
    binaryNaturalProvider,matchReq.name,name,lanes,decodeNaturalLane_refines rel.heap left u,
    decodeNaturalLane_refines rel.heap right v,failure,Bind.bind,Except.bind,Pure.pure,Except.pure]

theorem deny (rel : ConcreteRuntimeRel c w rt)
    (matchReq : ConcreteExternalRequestRel w creq req)
    (called : source.call req rt = .ok (sh.response rt))
    (ok : c.heap.AddressSpaceBudget 0) (short : ¬ c.heap.AddressSpaceBudget sh.cost) :
    ∃ err, provider.call creq c = .error (.target err) := by
  have same {a : Answer} (eq : a.shape.response rt = sh.response rt) : a.shape.cost = sh.cost := by
    apply price_eq rt eq
    rw [a.kind]
    cases sh with
    | natural | integer => rfl
    | scalar b => cases b <;> simp [PureExternalResultShape.cost] at short <;> contradiction
  by_cases name : req.name = ``Nat.add
  · simp only [source,name,↓reduceIte] at called
    simp only [provider,matchReq.name,name,↓reduceIte]
    obtain ⟨a,b,input,eq⟩ := NatFragment.Provider.implements _ _ _ called
    rw [← same (a := .natural (a+b)) eq.symm] at short
    exact ⟨_,addition rel matchReq input ok short⟩
  · simp only [source,name,↓reduceIte] at called
    simp only [provider,matchReq.name,name,↓reduceIte]
    obtain ⟨op,named,z,input,eq⟩ := Signed.implements _ _ _ called
    have price : Signed.bytes z = sh.cost :=
      (signedShape_eq z rt).2.2.symm.trans
        (same (a := .integer z) ((signedShape_eq z rt).2.1.trans eq))
    rw [← price] at short
    rw [Signed.handler rel matchReq named input,Signed.exhausted rel.heap.frontier ok short]
    exact ⟨_,rfl⟩

/-! Reach a failing import without assuming successful allocation or inventing a source fault. -/

def Stops (m : Wasm.Module) (host : Wasm.HostEnv Host) (p : StructuredWasmState Host)
    (cursor : Nat) : Prop :=
  ∃ n q err msg,
    FinitePath (StructuredWasmStep m host) n p q ∧
    q.store.host.runtime.heap.heapCursor = cursor ∧
    Traps m host (failed q.store err) msg q

theorem Stops.before {cursor : Nat} (path : FinitePath (StructuredWasmStep m host) n p q)
    (later : Stops m host q cursor) : Stops m host p cursor := by
  obtain ⟨_,_,_,_,tail,atEnd,trap⟩ := later
  exact ⟨_,_,_,_,path.trans tail,atEnd,trap⟩

variable {body : LCNF.Code .impure}
  {spec : ConcreteSupportedFunction program ctx body sym fn target hosts}

theorem external {sh : PureExternalResultShape}
    (site : ExternalCallShape ctx source rt env decl after v)
    (response : site.response = sh.response rt)
    (aligned : Focus spec source (sourceCodeState ctx rt env (.let decl tail))
      (.let decl tail) reserve p)
    (uses : p.store.host.externals = provider)
    (short : wordModulus < p.store.host.runtime.heap.heapCursor + sh.cost) :
    Stops target.wasmModule hosts.env p p.store.host.runtime.heap.heapCursor := by
  obtain ⟨_,_,_,_,st,ls,_,_,active,_⟩ := aligned
  have focus := active.core.core.focus
  rw [focus.targetStoreEq] at uses short ⊢
  obtain ⟨args,op,kind,imp,idx,slot,_,rest,_,q,_,path,ready⟩ :=
    focus.advance_external_stage_of_shape spec site spec.localsAligned
  obtain ⟨lanes,decoded,related⟩ := ready.decodeRequest
  have name := ready.operationName.symm.trans ready.operationMatches.name
  have same : op.request site.semanticArgs =
      declarationExternalRequest site.declaration site.semanticArgs := by
    simp [FirTalos.ExternalOperation.request,declarationExternalRequest,ready.operationName,
      name,ready.operationMatches.paramTypes,ready.operationMatches.resultType]
  have ok : source.call (op.request site.semanticArgs) rt = .ok (sh.response rt) := by
    rw [same,← response]; exact site.semanticCalled
  have budget := active.core.core.resources.current.budgetedPureExternal.1.2
  obtain ⟨err,denied⟩ := deny ready.callerStateRelated.1 related ok (budget.weaken (Nat.zero_le _))
    (fun h => (Nat.not_le_of_lt short) h.2)
  obtain ⟨hf,c,installed,law,run⟩ := ready.hostsSatisfy idx ready.inBounds
  rw [ready.contracted] at law
  cases Option.some.inj law
  have call := run st args
  change hf.invoke st args = externalStep op kind st args at call
  simp only [externalStep,decoded,ConcreteExternalImpl.invoke,uses,denied,Bind.bind,Except.bind] at call
  have count : imp.params.length = args.length := by
    have length := (ready.argumentsRelated.ofKindsRefine site.argumentsRefine).physicalLength
    rw [ready.parameterCount,ready.parameterSignature,length]
    simp
  obtain ⟨msg,trap⟩ := immediate (ls := ls) (below := ls.values) (args := args)
    ready.targetStoreEq ready.targetControlEq ready.imported installed count call
  refine ⟨_,_,err,msg,path,?_,?_⟩
  · rw [ready.targetStoreEq]
  · rw [ready.targetStoreEq]; exact trap

theorem literal {n : Nat}
    (op : decl.value = .lit (.nat n)) (kind : letValueKind decl = .ok .tobject)
    (aligned : Focus spec source (sourceCodeState ctx rt env (.let decl tail))
      (.let decl tail) reserve p)
    (short : wordModulus < p.store.host.runtime.heap.heapCursor + naturalAllocationBytes n) :
    Stops target.wasmModule hosts.env p p.store.host.runtime.heap.heapCursor := by
  obtain ⟨_,_,_,_,st,ls,_,_,active,_⟩ := aligned
  have focus := active.core.core.focus
  obtain ⟨code,tape,rest,slot,compiled,adapted,_,_,eq⟩ := CodeAdaptedWithSuffix.let_eq focus.adapted
  cases Except.ok.inj (compiled.symm.trans (compileLetValue_naturalLiteral op kind))
  cases h : FirTalos.callIndex? sym (.runtime (.literal (.nat n) .tobject)) with
  | none => simp [FirTalos.instructions,FirTalos.instruction,h] at adapted
  | some idx =>
    have shape : tape = [.call idx] := by
      simp [FirTalos.instructions,FirTalos.instruction,h] at adapted
      exact (Except.ok.inj adapted).symm
    rw [shape] at eq
    obtain ⟨imp,imported,inside,contract,params,_⟩ := spec.naturalLiteralCall h
    obtain ⟨hf,c,installed,law,run⟩ := spec.hostsSatisfy idx inside
    cases Option.some.inj (law.symm.trans contract)
    rw [focus.targetStoreEq] at short
    have budget := active.core.core.resources.current.budgetedPureExternal.1.2
    have fail := NatAddRun.exhausted (n := n) focus.stateRelated.1.heap.frontier
      (budget.weaken (Nat.zero_le _)) (fun h => (Nat.not_le_of_lt short) h.2)
    have call := run st []
    change hf.invoke st [] = naturalLiteralStep n st [] at call
    simp only [naturalLiteralStep,show (clearFailure st).host.runtime.heap = st.host.runtime.heap
      from rfl,fail] at call
    obtain ⟨msg,trap⟩ := immediate (ls := ls) (args := []) (below := ls.values)
      (tape := .localSet slot :: rest) focus.targetStoreEq
      (by rw [focus.targetControlEq,eq]; rfl) imported installed params call
    refine ⟨0,p,NatAddRun.failedRequest st.host.runtime.heap n,msg,.refl _,rfl,?_⟩
    rw [focus.targetStoreEq]; exact trap

end FirBlueprint.Targets.NumericFault
