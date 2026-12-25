import Batteries.Tactic.OpenPrivate
import FirTalos.HostedExternalFailures
import FirTalos.HostedExternalReplies
import FirTalos.HostedExternalVisibility
import FirTalos.HostedExternalSite
import FirTalos.HostedCacheSite

/-!
# Silent, public and reporting primitives at nonempty named calls

The actual dispatch consumes the arguments of the code image. The source
and target oracles may allocate or change the world. The observer law
identifies the returned event, and frugality recovers the budget including requested capacity.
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

/-- Construct the call site and the source oracle request from the same
nonempty declaration application. The caller can now apply either reply
rule to this site, given liveness of its map at the oracle boundary. -/
theorem CodeImage.prepareExternal {src : Spec.ExternalOracle .bits32} {decl : Spec.Decl} {idx : Nat}
    (current : CodeImage mod tables seed (entryContext mod fn #[] none) source fn labels
      [] outer frames (fun tr => tr.filterMap (services.observe oracle)) Eq st before)
    (ctrl : st.control = .code sc (.let d tail))
    (resultType : ImpureType.ofExpr? d.type = some ty)
    (call : d.value = .fap q.name args)
    (nonempty : args.isEmpty = false)
    (operands : args.mapM sc.arg = .ok q.args)
    (located : mod.program.findDecl? q.name = some decl)
    (external : decl.value = .extern q.attr)
    (regular : (mod.metaOf q.name).initClass = .regular)
    (parameters : decl.params.isEmpty = false)
    (result : ImpureType.ofExpr? decl.type = some q.result)
    (params : q.params = decl.params)
    (io : q.publicIO = (mod.metaOf q.name).publicIO)
    (mode : q.resultMode = (mod.metaOf q.name).resultMode)
    (inputs : Spec.RC.Inputs q.params.toList q.args.toList)
    (unique : (decl.params.toList.map (·.fvarId)).Nodup)
    (ordinary : Spec.isPanicCore q.name q.attr = false)
    (used : (q.result == .erased || q.result == .void) = false)
    (erased : ∀ (i : Nat) p a, decl.params[i]? = some p → args[i]? = some a →
      ImpureType.ofExpr? p.type = some .erased → a = .erased)
    (adapted : adapt source spell = .ok target)
    (index : callIndex? source (.declaration q.name) = some idx)
    (found : source.imports[idx]? = some sourceImport)
    (reached : atTime (returnMachine cache trap target.wasmModule hosts.env)
      start time = .inr before) :
    Spec.HostRule mod q ∧
    ∃ s : ExternalCallSite mod tables seed source target fn labels outer frames
      Observed (fun tr => tr.filterMap (services.observe oracle)) Eq
      sc d tail q.name args st before start cache trap hosts.env spell time src,
      source.imports[s.callIndex]? = some sourceImport ∧
      TraceRel (SpecValueRel s.am) s.concreteArgs.toArray q.args := by
  have checked : Spec.RC.Inputs decl.params.toList q.args.toList := params ▸ inputs
  have rule := externalCallRule_of_declaration (q := q) located external regular
    parameters result rfl rfl params rfl io mode checked unique ordinary used
  have suspended := source_fap_suspends (m := mod) (policy := Spec.stickyRcPolicy .bits32)
    (oracle := src) ctrl resultType call operands
  obtain ⟨s⟩ := current.externalSite (oracle := src) ctrl call nonempty located
    ⟨_,external⟩ ⟨ty,resultType,suspended⟩ checked.bind erased adapted reached rfl
  have eq := Option.some.inj (s.callResolved.symm.trans index)
  exact ⟨rule,s,by rw [eq]; exact found,
    s.argumentTrace_of_rule rule rfl ⟨ty,resultType,suspended⟩ inputs⟩

private theorem ExternalCallSite.operandFacts
    (s : ExternalCallSite mod tables seed source target fn labels outer frames
      Observed (fun tr => tr.filterMap (services.observe oracle)) Eq
      sc d tail q.name args st before start cache trap hosts.env spell time src)
    (rule : Spec.HostRule mod q)
    (ctrl : st.control = .code sc (.let d tail))
    (resultType : ImpureType.ofExpr? d.type = some ty)
    (call : d.value = .fap q.name args)
    (operands : args.mapM sc.arg = .ok q.args)
    (paramsTyped : Spec.RC.Inputs q.params.toList q.args.toList)
    (signature : q.params.toList.mapM (fun p =>
       (ImpureType.ofExpr? p.type).bind impureTypeToAbiKind?) =
        some sourceImport.signature.params.toList) :
    s.calleeDecl.params = q.params ∧
    TraceRel (SpecValueRel s.am) s.concreteArgs.toArray q.args ∧
    (importDecl sourceImport).params.length =
      (s.concreteArgs.map fun c => physicalOfLane c.toLaneValue).length ∧
    decodePhysicalLanes 0 sourceImport.signature.params.toList
      (s.concreteArgs.map fun c => physicalOfLane c.toLaneValue) =
        .ok (s.concreteArgs.map ConcreteValue.toLaneValue) := by
  have ready := rule.valid
  have params : s.calleeDecl.params = q.params := by
    obtain ⟨_,decl,found',_,params,_⟩ := ready
    have same := Option.some.inj (s.declarationFound.symm.trans found')
    subst decl
    exact params.symm
  have suspended := source_fap_suspends (policy := Spec.stickyRcPolicy .bits32)
    (oracle := src) (m := mod) ctrl resultType call operands
  have aligned := s.argumentTrace_of_rule rule rfl ⟨_,resultType,suspended⟩ paramsTyped
  obtain ⟨arity',decoded⟩ := decodeExternalArgs (i := 0) paramsTyped signature
    (by simpa only [Array.toArray_toList] using aligned :
      TraceRel (SpecValueRel s.am) s.concreteArgs.toArray q.args.toList.toArray)
  have arity : (importDecl sourceImport).params.length = q.params.size := by
    simpa [importDecl] using arity'
  exact ⟨params,aligned,by rw [List.length_map,s.concreteArgsLength,params,arity],decoded⟩

private theorem concrete_roundtrip (cs : List ConcreteValue) :
    (cs.map ConcreteValue.toLaneValue).toArray.map ConcreteValue.ofLaneValue = cs.toArray := by
  simp [List.map_map, Function.comp_def]

set_option maxHeartbeats 1200000 in
theorem CodeImage.advance_externalCall
    (current : CodeImage mod tables seed (entryContext mod fn #[] none) source fn labels
      [] outer frames (fun tr => tr.filterMap (services.observe oracle)) Eq st before)
    (sourceAt : Spec.atTime mod (Spec.stickyRcPolicy .bits32) src
      (Spec.start mod entry input.args input.rt) n = .inr st)
    (ctrl : st.control = .code sc (.let d tail))
    (resultType : ImpureType.ofExpr? d.type = some ty)
    (call : d.value = .fap q.name args)
    (operands : args.mapM sc.arg = .ok q.args)
    (s : ExternalCallSite mod tables seed source target fn labels outer frames
      Observed (fun tr => tr.filterMap (services.observe oracle)) Eq
      sc d tail q.name args st before start cache trap hosts.env spell time src)
    (rule : Spec.HostRule mod q)
    (admissible : Spec.ExternalOracle.Admissible mod src)
    (related : OracleRel mod (LiveMappedHeapRel tables) src oracle)
    (frugal : Frugal mod (LiveMappedHeapRel tables) src oracle)
    (owns : Spec.Ownership mod st.rt (Spec.requestRoots caller q) o)
    (closed : ∀ l, Spec.Reachable st.rt.heap q.args l → Spec.Closed o l)
    (room : before.store.host.runtime.heap.heapCursor + heapBytes h + requestBytes st.rt.heap q ≤
      wordModulus + heapBytes st.rt.heap)
    (reply : src q st.rt.heap st.rt.world = .ok v h world report)
    (inputs : q.args.mapM (Spec.observe st.rt.heap) = .ok xs)
    (output : Spec.observe h v = .ok r)
    (binding : Spec.checkedValue v ty = .ok v)
    (resolved : FirTalos.Concrete.resolveHosts source = .ok hosts)
    (external : sourceImport.key = .external q.name)
    (metadata : sourceImport.externalTypes? = some types)
    (result : sourceImport.signature.results = #[kind])
    (abi : impureTypeToAbiKind? q.result = some kind)
    (adapter : before.store.host.externals = externalImplOfOracle oracle)
    (observer : ExternalOracleObservationAt services oracle
      (concreteExternalRequest (externalOperationOfImport q.name types sourceImport) kind
        (s.concreteArgs.map ConcreteValue.toLaneValue).toArray) before.store.host.runtime)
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
      WithinBudget after.store.host.runtime.heap next ∧
      TraceRel Eq (after.store.host.runtime.trace.filterMap (services.observe oracle))
        (publicObservedTrace mod next.trace) ∧
      after.store.host.runtime.world = next.world ∧ after.frames = frames ∧
      (∃ locals am',
        after.control = .running locals (s.restProgram ++ outer) ∧ locals.values = [] ∧
        s.am.Extends am' ∧ LiveMappedHeapRel tables next.heap after.store.host.runtime.heap am' ∧
        Nonempty (LocalImage am' (Spec.boundScope sc d.fvarId v) (fun _ => True) fn locals)) ∧
      ((WithinCharge after.store.host.runtime.heap h ∨ requestBytes st.rt.heap q = 0) →
        CodeImage mod tables seed (entryContext mod fn #[] none) source fn labels [] outer frames
          (fun tr => tr.filterMap (services.observe oracle)) Eq out after) := by
  have ready := rule.valid
  obtain ⟨params,aligned,count,decoded⟩ := s.operandFacts (sourceImport := sourceImport)
    rule ctrl resultType call operands paramsTyped signature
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
  have obsEq : obs = if Spec.isPublic mod ⟨q.name,xs,r,world,report⟩ then
      some (observed mod ⟨q.name,xs,r,world,report⟩) else none := by
    rw [externalEvent_isPublic rule]
    split
    next visible =>
      rw [ite_eq_left visible] at seen
      exact seen xs r inputs output
    next hidden =>
      rw [ite_eq_right hidden] at seen
      exact seen
  have bound := resources.2 _ _ _ _ _ _ _ _ reply ok
  let lanes := s.concreteArgs.map ConcreteValue.toLaneValue
  let request := concreteExternalRequest (externalOperationOfImport q.name types sourceImport)
    kind lanes.toArray
  have concrete : oracle q.name (lanes.toArray.map ConcreteValue.ofLaneValue)
      before.store.host.runtime.heap before.store.host.runtime.world =
        .ok c mem world obs := by
    rw [current.world,concrete_roundtrip]
    exact ok
  obtain ⟨final,called,outHeap,outWorld,outTrace,outAdapter⟩ :=
    externalImport_oracle_ok_atTime (below := []) s.adapted resolved found external metadata
      result adapter count (List.append_nil _).symm decoded (resultLane post.typed abi val)
      concrete s.atCall
  have trace := traceRel_pushExternalReply (runtime := before.store.host.runtime)
    (request := request) (sourceEvent := ⟨q.name,xs,r,world,report⟩)
    current.trace observer concrete obsEq
  dsimp only [request, lanes] at trace
  rw [← outTrace] at trace
  have hr : LiveMappedHeapRel tables h final.host.runtime.heap am' := by
    rw [outHeap]
    exact preserved
  rw [← outHeap] at bound
  -- WithinBudget.external is specialized to HeapRel. Hosted oracles use
  -- LiveMappedHeapRel, so use their frugality bound at this live map.
  have budget : WithinBudget final.host.runtime.heap
      ⟨h,st.rt.globals,world,st.rt.trace.push ⟨q.name,xs,r,world,report⟩⟩ := by
    have initial := WithinCharge.budget (rt := st.rt) s.charge
    have cost := bound
    simp only [requestBytes,inputs] at cost
    unfold WithinBudget at *
    simp only [traceBytes_push]
    omega
  rw [params] at called
  have setAt : atTime (returnMachine cache trap target.wasmModule hosts.env)
      start (time + q.params.size + 1) =
    .inr ⟨final,.running {s.ls with values := physicalOfLane c.toLaneValue :: s.ls.values}
      (.localSet s.destination :: (s.restProgram ++ outer)),frames⟩ := by
    rw [s.valuesEmpty]
    exact called
  obtain ⟨locals,atAfter,stack,assigned⟩ := CodeImage.resumeEffectLocal
    s.localImage s.valuesEmpty s.destinationResolved ext val setAt
  refine ⟨_,atAfter,outAdapter,budget,trace,outWorld,rfl,
    ⟨locals,am',rfl,stack,ext,hr,assigned⟩,?_⟩
  intro stronger
  have charge : WithinCharge final.host.runtime.heap h := by
    rcases stronger with charged | free
    · exact charged
    · have original := s.charge
      unfold WithinCharge at *
      omega
  exact ⟨trace,outWorld,rfl,_,tail,s.restCode,s.restProgram,locals,am',rfl,
    s.tailCompiled,s.tailEmitted,rfl,stack,s.ext.trans ext,hr.1,charge,assigned⟩

/- Failures on the same reached code image. The first two cases use the
source reply and preserve its classified failure. Exhaustion is a target
reply and exposes exactly the fallback chosen by the service. -/
set_option maxHeartbeats 1200000 in
theorem CodeImage.advance_externalFailures
    (current : CodeImage mod tables seed (entryContext mod fn #[] none) source fn labels
      [] outer frames (fun tr => tr.filterMap (services.observe oracle)) Eq st before)
    (sourceAt : Spec.atTime mod (Spec.stickyRcPolicy .bits32) src
      (Spec.start mod entry input.args input.rt) n = .inr st)
    (ctrl : st.control = .code sc (.let d tail))
    (resultType : ImpureType.ofExpr? d.type = some ty)
    (call : d.value = .fap q.name args)
    (operands : args.mapM sc.arg = .ok q.args)
    (s : ExternalCallSite mod tables seed source target fn labels outer frames
      Observed (fun tr => tr.filterMap (services.observe oracle)) Eq
      sc d tail q.name args st before start cache (services.trap oracle) hosts.env spell time src)
    (rule : Spec.HostRule mod q)
    (related : OracleRel mod (LiveMappedHeapRel tables) src oracle)
    (law : ExternalOracleTrapLaw services oracle)
    (resolved : FirTalos.Concrete.resolveHosts source = .ok hosts)
    (external : sourceImport.key = .external q.name)
    (metadata : sourceImport.externalTypes? = some types)
    (result : sourceImport.signature.results = #[kind])
    (adapter : before.store.host.externals = externalImplOfOracle oracle)
    (live : ∀ l a, s.am l = some a → Spec.LiveAt st.rt.heap l)
    (paramsTyped : Spec.RC.Inputs q.params.toList q.args.toList)
    (found : source.imports[s.callIndex]? = some sourceImport)
    (signature : q.params.toList.mapM (fun p =>
       (ImpureType.ofExpr? p.type).bind impureTypeToAbiKind?) =
        some sourceImport.signature.params.toList) :
    (∀ msg, src q st.rt.heap st.rt.world = .refuse msg →
      Spec.atTime mod (Spec.stickyRcPolicy .bits32) src
        (Spec.start mod entry input.args input.rt) (n + 2) =
          .inl (.definedFail st.rt.trace st.rt.world (.externalRefusal q.name msg)) ∧
      atTime (returnMachine cache (services.trap oracle) target.wasmModule hosts.env)
        start (time + q.params.size + 1) =
          .inl (.definedFail before.store.host.runtime.trace st.rt.world (.externalRefusal q.name msg))) ∧
    (∀ msg, src q st.rt.heap st.rt.world = .panic msg →
      Spec.atTime mod (Spec.stickyRcPolicy .bits32) src
        (Spec.start mod entry input.args input.rt) (n + 2) =
          .inl (.definedFail st.rt.trace st.rt.world (.panic msg)) ∧
      atTime (returnMachine cache (services.trap oracle) target.wasmModule hosts.env)
        start (time + q.params.size + 1) =
          .inl (.definedFail before.store.host.runtime.trace st.rt.world (.panic msg))) ∧
    (∀ witness, oracle q.name s.concreteArgs.toArray before.store.host.runtime.heap
        st.rt.world = .exhausted witness →
      atTime (returnMachine cache (services.trap oracle) target.wasmModule hosts.env)
        start (time + q.params.size + 1) =
        .inl (services.trap oracle (time + q.params.size)
          (externalTrapStore before.store
            (.source (.runtime (.malformed "target oracle exhausted")))))) := by
  have ready := rule.valid
  obtain ⟨params,aligned,count,decoded⟩ := s.operandFacts (sourceImport := sourceImport)
    rule ctrl resultType call operands paramsTyped signature
  have heap : LiveMappedHeapRel tables st.rt.heap before.store.host.runtime.heap s.am :=
    ⟨s.heap,live⟩
  have argsRel : TraceRel (SpecValueRel s.am)
      ((s.concreteArgs.map ConcreteValue.toLaneValue).toArray.map ConcreteValue.ofLaneValue)
      q.args := by rw [concrete_roundtrip]; exact aligned
  have atCall := s.atCall
  rw [params] at atCall
  refine ⟨?_,?_,?_⟩
  · intro msg reply
    obtain ⟨susp,step,failed,_⟩ := externalFap_refusal_simulation
      (policy := Spec.stickyRcPolicy .bits32) (below := []) ctrl resultType call operands
      rfl rfl rule reply heap current.world services current.trace argsRel related law
      s.adapted resolved found external metadata result rfl adapter count
      (List.append_nil _).symm decoded atCall
    rw [current.world] at failed
    refine ⟨?_,failed⟩
    rw [Spec.atTime,Spec.atTime,sourceAt]
    simp only [susp,step]
  · intro msg reply
    obtain ⟨susp,step,failed,_⟩ := externalFap_panic_simulation
      (policy := Spec.stickyRcPolicy .bits32) (below := []) ctrl resultType call operands
      rfl rfl rule reply heap current.world services current.trace argsRel related law
      s.adapted resolved found external metadata result rfl adapter count
      (List.append_nil _).symm decoded atCall
    rw [current.world] at failed
    refine ⟨?_,failed⟩
    rw [Spec.atTime,Spec.atTime,sourceAt]
    simp only [susp,step]
  · intro witness reply
    have actual : oracle q.name
        ((s.concreteArgs.map ConcreteValue.toLaneValue).toArray.map ConcreteValue.ofLaneValue)
        before.store.host.runtime.heap before.store.host.runtime.world =
          .exhausted witness := by rw [current.world,concrete_roundtrip]; exact reply
    obtain ⟨failed,rfl,step⟩ := externalCall_oracle_exhaustion_fallback (q := q) (below := [])
      s.adapted resolved found external metadata result rfl adapter count
      (List.append_nil _).symm decoded actual atCall
    exact step

end FirTalos.HostedSteps
