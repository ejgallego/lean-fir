import Batteries.Tactic.OpenPrivate
import FirTalos.HostedExternalSource
import FirTalos.HostedExternalReplies
import FirTalos.HostedExternalVisibility
import FirTalos.HostedExternalSite
import FirTalos.HostedCacheSite

/-!
# Public I/O and reported primitives at nonempty named calls

The actual dispatch consumes the arguments of the code image. The source
and target oracles may allocate or change the world. The observer law
identifies the returned event, and frugality recovers the charge invariant.
-/

namespace FirTalos.HostedSteps

open Lean Lean.Compiler Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Simulation
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open FirTalos.Concrete FirTalos.Correctness FirTalos.GenericTargetMachine FirTalos.Simulation
open FirTalos.HostedTrace


open Fir.Compiler.Primitives
open private resultLane from FirTalos.HostedOracleRelated

variable {mod : Spec.Module} {tables : ClosureTables} {seed : AddrMap}
  {source : Fir.Wasm.Module} {fn : Fir.Wasm.Function} {labels : LabelContext}
  {target : AdaptedModule} {hosts : FirTalos.Concrete.ResolvedHosts}
  {outer : Wasm.Program} {frames : List StructuredWasmFrame}
  {before start : StructuredWasmState Host} {cache : CacheProjection}
  {trap : Nat → Wasm.Store Host → HostedOutcome} {time n : Nat} {entry : Name}
  {sc : Spec.Scope .bits32} {tail : Spec.Code} {d : LCNF.LetDecl .impure}
  {args : Array Spec.Arg} {st : Spec.State .bits32}
  {sourceImport : Fir.Wasm.Import} {types : ExternalTypes} {kind : AbiKind}
  {input : SourceInput} {src : Spec.ExternalOracle .bits32} {oracle : TargetOracle}
  {services : HostServices} {spell : Name → String}
  {q : Spec.Request .bits32} {caller : Spec.Roots} {o : Spec.OpenSlots}
  {v : Spec.Value .bits32} {h : Spec.Heap .bits32} {world : Nat} {report : Option String}
  {xs : Array (Spec.ObservableValue .bits32)} {r : Spec.ObservableValue .bits32}
  {ty : ImpureType}

private theorem lane_eq {a b : Fir.Wasm.ValueType} (same : (a == b) = true) : a = b := by
  cases a <;> cases b <;> first | rfl | contradiction

/-- The actual argument values decode at the import's parameter types.
Erased values use the erased lane. No concrete argument is assumed as an
extra output of the adapter. -/
private theorem decodeExternalArgs {am : AddrMap} {ps : List Spec.Param}
    {cs : List ConcreteValue} {vs : List (Spec.Value .bits32)}
    {ks : List AbiKind} {i : Nat}
    (typed : Spec.RC.Inputs ps vs)
    (signature : ps.mapM (fun p => (ImpureType.ofExpr? p.type).bind impureTypeToAbiKind?) =
      some ks)
    (related : TraceRel (SpecValueRel am) cs.toArray vs.toArray) :
    ks.length = ps.length ∧
    decodePhysicalLanes i ks (cs.map fun c => physicalOfLane c.toLaneValue) =
      .ok (cs.map ConcreteValue.toLaneValue) := by
  induction typed generalizing i cs ks with
  | nil =>
    have length : cs.length = 0 := by simpa using related.1
    have empty := List.eq_nil_of_length_eq_zero length
    subst cs
    simp at signature
    subst ks
    exact ⟨rfl,rfl⟩
  | @cons p v t ps vs ty ok inputs ih =>
    cases cs with
    | nil => simpa using related.1
    | cons c cs =>
      have head : SpecValueRel am c v := related.2 0 (by simp) (by simp)
      have rest : TraceRel (SpecValueRel am) cs.toArray vs.toArray := by
        simp only [TraceRel, List.size_toArray, List.length_cons, List.getElem_toArray] at *
        exact ⟨Nat.succ.inj related.1, fun j h₁ h₂ =>
          related.2 (j+1) (Nat.succ_lt_succ h₁) (Nat.succ_lt_succ h₂)⟩
      cases abi : impureTypeToAbiKind? t with
      | none => simp [List.mapM_cons,ty,abi] at signature
      | some k =>
        cases more : ps.mapM (fun p => (ImpureType.ofExpr? p.type).bind impureTypeToAbiKind?) with
        | none => simp [List.mapM_cons,ty,abi,more] at signature
        | some moreKinds =>
          have kinds : k :: moreKinds = ks := by
            simpa [List.mapM_cons,ty,abi,more] using signature
          subst ks
          obtain ⟨length,decoded⟩ := ih (i := i+1) more rest
          have lane := decodePhysicalLane_physicalOfConcreteValue
            (value := c) (kind := k) (lane_eq (resultLane ok.matches abi head)).symm
          exact ⟨by simp [length], by
            simp [decodePhysicalLanes,lane,decoded,Bind.bind,Except.bind,pure,Except.pure]⟩

private theorem concrete_roundtrip (cs : List ConcreteValue) :
    (cs.map ConcreteValue.toLaneValue).toArray.map ConcreteValue.ofLaneValue = cs.toArray := by
  simp [List.map_map, Function.comp_def]

set_option maxHeartbeats 1200000 in
theorem CodeImage.advance_externalCall
    (current : CodeImage mod tables seed (entryContext mod fn #[] none) source fn labels
      [] outer frames id (fun e o => services.observe oracle e = o) st before)
    (sourceAt : Spec.atTime mod (Spec.stickyRcPolicy .bits32) src
      (Spec.start mod entry input.args input.rt) n = .inr st)
    (ctrl : st.control = .code sc (.let d tail))
    (resultType : ImpureType.ofExpr? d.type = some ty)
    (call : d.value = .fap q.name args)
    (operands : args.mapM sc.arg = .ok q.args)
    (s : ExternalCallSite mod tables seed source target fn labels outer frames
      ConcreteExternalEvent id (fun e o => services.observe oracle e = o)
      sc d tail q.name args st before start cache trap hosts.env spell time src)
    (rule : Spec.HostRule mod q)
    (admissible : Spec.ExternalOracle.Admissible mod src)
    (related : OracleRel mod (LiveMappedHeapRel tables) src oracle)
    (frugal : Frugal mod (LiveMappedHeapRel tables) src oracle)
    (owns : Spec.Ownership mod st.rt (Spec.requestRoots caller q) o)
    (closed : ∀ l, Spec.Reachable st.rt.heap q.args l → Spec.Closed o l)
    (room : before.store.host.runtime.heap.heapCursor + heapBytes h ≤
      wordModulus + heapBytes st.rt.heap)
    (reply : src q st.rt.heap st.rt.world = .ok v h world report)
    (visible : (q.publicIO || report.isSome) = true)
    (inputs : q.args.mapM (Spec.observe st.rt.heap) = .ok xs)
    (output : Spec.observe h v = .ok r)
    (binding : Spec.checkedValue v ty = .ok v)
    (resolved : FirTalos.Concrete.resolveHosts source = .ok hosts)
    (external : sourceImport.key = .external q.name)
    (metadata : sourceImport.externalTypes? = some types)
    (result : sourceImport.signature.results = #[kind])
    (abi : impureTypeToAbiKind? q.result = some kind)
    (adapter : before.store.host.externals = externalImplOfOracle oracle)
    (observer : ExternalOracleObservationLaw services oracle)
    (live : ∀ l a, s.am l = some a → Spec.LiveAt st.rt.heap l)
    (paramsTyped : Spec.RC.Inputs q.params.toList q.args.toList)
    (found : source.imports[s.callIndex]? = some sourceImport)
    (signature : q.params.toList.mapM (fun p =>
       (ImpureType.ofExpr? p.type).bind impureTypeToAbiKind?) =
        some sourceImport.signature.params.toList) :
    let next : Spec.Runtime .bits32 :=
      ⟨h,st.rt.globals,world,st.rt.trace.push ⟨q.name,xs,r,world,report⟩⟩
    let out : Spec.State .bits32 := ⟨.code (Spec.boundScope sc d.fvarId v) tail,st.frames,next⟩
    Spec.atTime mod (Spec.stickyRcPolicy .bits32) src
      (Spec.start mod entry input.args input.rt) (n + 3) = .inr out ∧
    ∃ after,
      atTime (returnMachine cache trap target.wasmModule hosts.env)
        start (time + q.params.size + 2) = .inr after ∧
      after.store.host.externals = externalImplOfOracle oracle ∧
      CodeImage mod tables seed (entryContext mod fn #[] none) source fn labels [] outer frames
        id (fun e o => services.observe oracle e = o) out after := by
  have ready := rule.valid
  have params : s.calleeDecl.params = q.params := by
    obtain ⟨_,decl,found',_,params,_⟩ := ready
    have same := Option.some.inj (s.declarationFound.symm.trans found')
    subst decl
    exact params.symm
  have post := admissible.preserves st.rt caller q o ready owns closed v h world report reply
  have checked : Spec.checkedValue v q.result = .ok v := by
    simp [Spec.checkedValue,rule.value,Spec.ensure,post.typed,Bind.bind,Except.bind,
      pure,Except.pure]
  have worldOK : q.publicIO = true ∨ world = st.rt.world := by
    cases io : q.publicIO with
    | true => exact .inl rfl
    | false => exact .inr (post.privateWorld (by simp [io]))
  have event := external_ok_event rule reply checked post.monotone worldOK inputs output
  have suspended := source_fap_suspends (policy := Spec.stickyRcPolicy .bits32)
    (oracle := src) (m := mod) ctrl resultType call operands
  have aligned := s.argumentTrace_of_rule rule rfl ⟨_,resultType,suspended⟩ paramsTyped
  obtain ⟨arity',decoded⟩ := decodeExternalArgs (i := 0) paramsTyped signature
    (by simpa only [Array.toArray_toList] using aligned :
      TraceRel (SpecValueRel s.am) s.concreteArgs.toArray q.args.toList.toArray)
  have arity : (importDecl sourceImport).params.length = q.params.size := by
    simpa [importDecl] using arity'
  obtain ⟨step,bind⟩ := externalCall_success_then_resume (policy := Spec.stickyRcPolicy .bits32)
    (frames := st.frames) (sc := sc) (binder := d.fvarId) (tail := tail) rule event binding
  refine ⟨?_,?_⟩
  · rw [Spec.atTime,Spec.atTime,Spec.atTime,sourceAt]
    simp only [suspended,step,bind,Spec.boundScope]
  have heap : LiveMappedHeapRel tables st.rt.heap before.store.host.runtime.heap s.am :=
    ⟨s.heap,live⟩
  have pair := related q st.rt.heap _ _ _ st.rt.world ready heap aligned
  have resources := frugal q st.rt.heap _ _ _ st.rt.world ready heap aligned
  rw [reply] at pair
  rcases pair with ⟨w,exhausted⟩ | ⟨c,mem,am',obs,ok,_,ext,preserved,val,seen⟩
  · exact False.elim (resources.1 v h world report reply room w exhausted)
  rw [ite_eq_left visible] at seen
  have obsEq := seen xs r inputs output
  subst obs
  have bound := resources.2 _ _ _ _ _ _ _ _ reply ok
  let lanes := s.concreteArgs.map ConcreteValue.toLaneValue
  let request := concreteExternalRequest (externalOperationOfImport q.name types sourceImport)
    kind lanes.toArray
  have concrete : oracle q.name (lanes.toArray.map ConcreteValue.ofLaneValue)
      before.store.host.runtime.heap before.store.host.runtime.world =
        .ok c mem world (some (observed mod ⟨q.name,xs,r,world,report⟩)) := by
    rw [current.world,concrete_roundtrip]
    exact ok
  have count : (importDecl sourceImport).params.length =
      (s.concreteArgs.map fun c => physicalOfLane c.toLaneValue).length := by
    rw [List.length_map,s.concreteArgsLength,params,arity]
  obtain ⟨final,called,outHeap,outWorld,outTrace,outAdapter⟩ :=
    externalImport_oracle_ok_atTime (below := []) s.adapted resolved found external metadata
      result adapter count (List.append_nil _).symm decoded (resultLane post.typed abi val)
      concrete s.atCall
  have trace := traceRel_pushPublicExternalReply (runtime := before.store.host.runtime)
    (request := request) (sourceEvent := ⟨q.name,xs,r,world,report⟩)
    current.trace ((externalEvent_isPublic rule).trans visible) observer concrete rfl
  dsimp only [id, request, lanes] at trace
  rw [← outTrace] at trace
  have hr : HeapRel tables h final.host.runtime.heap am' := outHeap.symm ▸ preserved.1
  have charge : WithinCharge final.host.runtime.heap h := by
    have charge := s.charge
    rw [outHeap]
    unfold WithinCharge at *
    omega
  rw [params] at called
  have setAt : atTime (returnMachine cache trap target.wasmModule hosts.env)
      start (time + q.params.size + 1) =
    .inr ⟨final,.running {s.ls with values := physicalOfLane c.toLaneValue :: s.ls.values}
      (.localSet s.destination :: (s.restProgram ++ outer)),frames⟩ := by
    rw [s.valuesEmpty]
    exact called
  obtain ⟨after,atAfter,same,image⟩ := CodeImage.resumeEffect
    (rt := ⟨h,st.rt.globals,world,st.rt.trace.push ⟨q.name,xs,r,world,report⟩⟩)
    (saved := st.frames) (view := id) (outer := outer) s.localImage s.valuesEmpty s.ext
    s.destinationResolved s.tailCompiled s.tailEmitted ext val hr charge trace outWorld setAt
  exact ⟨after,atAfter,by rw [same]; exact outAdapter,image⟩

end FirTalos.HostedSteps
