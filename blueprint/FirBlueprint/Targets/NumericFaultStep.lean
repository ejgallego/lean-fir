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

/-- Reconstruct the header check from the requested extent, even if the
entire object is larger than wasm32. Tagged results cost at most 40. -/
def reason (name : Name) (cursor bytes : Nat) : MemoryError :=
  let count := (bytes - headerBytes) / Fir.Wasm.Concrete.target.semanticSlotBytes
  if count < UInt32.size then .addressSpaceExhausted (cursor + bytes)
  else .headerValueOverflow (if name = ``Nat.add then "natural limb count" else "integer limb count") count

def requestError (decl : LCNF.LetDecl .impure) (cursor bytes : Nat) :=
  match decl.value with
  | .fap name _ => reason name cursor bytes
  | _ => reason ``Nat.add cursor bytes

theorem extent (n : Nat) :
    (align8 (headerBytes + Fir.Wasm.Concrete.target.semanticSlotBytes * n) - headerBytes) /
      Fir.Wasm.Concrete.target.semanticSlotBytes = n := by
  change (((32 + 8*n + 7) / 8) * 8 - 32) / 8 = n
  omega

theorem small (name : Name) (cursor : Nat) {bytes : Nat} (h : bytes ≤ wordModulus) :
    reason name cursor bytes = .addressSpaceExhausted (cursor + bytes) := by
  have fit : (bytes - headerBytes) / Fir.Wasm.Concrete.target.semanticSlotBytes < UInt32.size := by
    change (bytes - 32) / 8 < 4294967296
    unfold wordModulus at h
    omega
  simp [reason,fit]

theorem naturalError (heap : MemoryState) (n : Nat) :
    NatAddRun.failedRequest heap n = reason ``Nat.add heap.heapCursor (naturalAllocationBytes n) := by
  by_cases tagged : n ≤ maxTaggedPayload
  · have fit : naturalAllocationBytes n ≤ wordModulus := by
      rw [naturalAllocationBytes,ite_eq_left tagged]
      split <;> decide
    simp [NatAddRun.failedRequest,tagged,small _ _ fit]
  · simp [NatAddRun.failedRequest,tagged,naturalAllocationBytes,reason,extent]

theorem signedError (heap : MemoryState) (z : Int) (ne : name ≠ ``Nat.add) :
    Signed.failed heap z = reason name heap.heapCursor (Signed.bytes z) := by
  unfold Signed.failed Signed.bytes
  cases h : Signed.tag? z with
  | none => simp [reason,integerAllocationBytes,extent,ne]
  | some n =>
    have fit : naturalAllocationBytes n ≤ wordModulus := by
      rw [naturalAllocationBytes,ite_eq_left (Signed.payloadBound h).1]
      split <;> decide
    simp [naturalError,small _ _ fit]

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

/-- A proof-side failure condition on the installed table. The usual
result laws only specify paid requests. -/
def Rejects (table : ConcreteExternalImpl) : Prop :=
  ∀ {c : ConcreteRuntimeState} {w : RefinementWitness} {rt : RuntimeState}
    {creq : ConcreteExternalRequest} {req : ExternalRequest} {sh : PureExternalResultShape},
    ConcreteRuntimeRel c w rt → ConcreteExternalRequestRel w creq req →
    source.call req rt = .ok (sh.response rt) →
    c.heap.AddressSpaceBudget 0 → ¬ c.heap.AddressSpaceBudget sh.cost →
    table.call creq c = .error (.target (reason req.name c.heap.heapCursor sh.cost))

theorem rejects : Rejects provider := by
  intro c w rt creq req sh rel matchReq called ok short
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
    rw [← same (a := .natural (a+b)) eq.symm] at short ⊢
    rw [addition rel matchReq input ok short,naturalError]
    rfl
  · simp only [source,name,↓reduceIte] at called
    simp only [provider,matchReq.name,name,↓reduceIte]
    obtain ⟨op,named,z,input,eq⟩ := Signed.implements _ _ _ called
    have price : Signed.bytes z = sh.cost :=
      (signedShape_eq z rt).2.2.symm.trans
        (same (a := .integer z) ((signedShape_eq z rt).2.1.trans eq))
    rw [← price] at short ⊢
    rw [Signed.handler rel matchReq named input,Signed.exhausted rel.heap.frontier ok short]
    rw [signedError _ _ name]
    rfl

/-! Reach a failing import without assuming successful allocation or inventing a source fault. -/

def Stops (m : Wasm.Module) (host : Wasm.HostEnv Host) (p : StructuredWasmState Host)
    (cursor completed : Nat) (err : MemoryError) : Prop :=
  ∃ n q msg,
    FinitePath (StructuredWasmStep m host) n p q ∧
    q.store.host.runtime.heap.heapCursor = cursor ∧
    q.store.host.runtime.trace.size = completed ∧
    Traps m host (failed q.store err) msg q

theorem Stops.before {cursor completed : Nat} {err : MemoryError} (path : FinitePath (StructuredWasmStep m host) n p q)
    (later : Stops m host q cursor completed err) : Stops m host p cursor completed err := by
  obtain ⟨_,_,_,tail,atEnd,trap⟩ := later
  exact ⟨_,_,_,path.trans tail,atEnd,trap⟩

variable {body : LCNF.Code .impure}
  {spec : ConcreteSupportedFunction program ctx body sym fn target hosts}

theorem external {sh : PureExternalResultShape}
    (site : ExternalCallShape ctx source rt env decl after v)
    (response : site.response = sh.response rt)
    (aligned : Focus spec source (sourceCodeState ctx rt env (.let decl tail))
      (.let decl tail) reserve p)
    (uses : Rejects p.store.host.externals)
    (short : wordModulus < p.store.host.runtime.heap.heapCursor + sh.cost) :
    Stops target.wasmModule hosts.env p p.store.host.runtime.heap.heapCursor rt.trace.size
      (requestError decl p.store.host.runtime.heap.heapCursor sh.cost) := by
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
  have denied := uses ready.callerStateRelated.1 related ok (budget.weaken (Nat.zero_le _))
    (fun h => (Nat.not_le_of_lt short) h.2)
  obtain ⟨hf,c,installed,law,run⟩ := ready.hostsSatisfy idx ready.inBounds
  rw [ready.contracted] at law
  cases Option.some.inj law
  have call := run st args
  change hf.invoke st args = externalStep op kind st args at call
  simp only [externalStep,decoded,ConcreteExternalImpl.invoke,denied,Bind.bind,Except.bind] at call
  have count : imp.params.length = args.length := by
    have length := (ready.argumentsRelated.ofKindsRefine site.argumentsRefine).physicalLength
    rw [ready.parameterCount,ready.parameterSignature,length]
    simp
  obtain ⟨msg,trap⟩ := immediate (ls := ls) (below := ls.values) (args := args)
    ready.targetStoreEq ready.targetControlEq ready.imported installed count call
  refine ⟨_,_,msg,path,?_,?_,?_⟩
  · rw [ready.targetStoreEq]
  · rw [ready.targetStoreEq]; exact focus.stateRelated.1.trace.size
  · rw [ready.targetStoreEq,requestError,site.valueEq]
    simp only [FirTalos.ExternalOperation.request,ready.operationName] at trap
    exact trap

theorem literal {n : Nat}
    (op : decl.value = .lit (.nat n)) (kind : letValueKind decl = .ok .tobject)
    (aligned : Focus spec source (sourceCodeState ctx rt env (.let decl tail))
      (.let decl tail) reserve p)
    (short : wordModulus < p.store.host.runtime.heap.heapCursor + naturalAllocationBytes n) :
    Stops target.wasmModule hosts.env p p.store.host.runtime.heap.heapCursor rt.trace.size
      (requestError decl p.store.host.runtime.heap.heapCursor (naturalAllocationBytes n)) := by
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
    refine ⟨0,p,msg,.refl _,rfl,?_,?_⟩
    · rw [focus.targetStoreEq]; exact focus.stateRelated.1.trace.size
    rw [focus.targetStoreEq,requestError,op]
    rw [naturalError] at trap
    exact trap

end FirBlueprint.Targets.NumericFault
