import FirBlueprint.Targets.RootedPureAdvance
import FirBlueprint.Targets.ExternalSiteCurrent
import FirBlueprint.Targets.NamedEvidence

/-! Reusable paid external binding advance in the actual compiler semantics.

Generalizes `Rooted.pureAdvance` from `PureExternalResultShape` (pure
world-preserving arithmetic/scalar externals) to an explicit local paid
handler response law `PaidResponseAt`, supporting both:
- effectful world/trace updates (preserving literal concrete trace prefix
  equality via `ConcreteRuntimeState.applyExternalResponse`), and
- positive heap allocation charges `cost ≤ reserve`, consuming the exact
  invocation reserve `reserve` into `reserve - cost` at the continuation
  `Focus` without universal quantification over an arbitrary weakened reserve.

Headroom (`AddressSpaceBudget (reserve - cost)`) and exact cursor displacement
(`heapCursor = old + cost`) are kept strictly separate: cursor displacement is
derived only when the handler's own step postcondition `extra` supplies it. -/

set_option autoImplicit false

open private externalNamedResultCompiledForValidation from FirTalos.ConcreteStructuredValidation
open private executeStep_source_return from FirTalos.Correctness.Program

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry

namespace FirBlueprint.Targets.Rooted

variable {program : Fir.LeanIR.ImpureProgram} {ctx : Fir.Wasm.Context}
  {sym : Fir.Wasm.Module} {fn : Fir.Wasm.Function} {target : FirTalos.AdaptedModule}
  {hosts : ResolvedHosts} {impl : ExternalImpl} {rt after : RuntimeState}
  {env : Env} {decl : LCNF.LetDecl .impure} {body tail : LCNF.Code .impure} {val : Value}
  {spec : ConcreteSupportedFunction program ctx body sym fn target hosts}
  {st : Wasm.Store Host} {w : RefinementWitness} {locals : Wasm.Locals}
  {physical : StructuredWasmState Host} {reserve cost : Nat}
  {op : FirTalos.ExternalOperation} {kind : AbiKind} {args : List Wasm.Value}

/-! ### Local paid external response law -/

/-- Local paid response law for a single actual external call `(req, kind)` at
explicit invocation reserve `reserve`, charge `cost ≤ reserve`, and
caller-chosen response postcondition `extra`.

Requires no purity assumption (`world` and `trace` may change arbitrarily),
no target WP premise, and no uniform address-space safety law. -/
def PaidResponseAt (req : ExternalRequest) (kind : AbiKind)
    (concreteImpl : ConcreteExternalImpl) (sourceImpl : ExternalImpl)
    (rt : RuntimeState) (sResp : ExternalResponse)
    (reserve cost : Nat)
    (extra : ConcreteExternalRequest → ConcreteRuntimeState →
      ConcreteExternalResponse → Prop) : Prop :=
  ∀ {crt : ConcreteRuntimeState} {w : RefinementWitness} {cReq : ConcreteExternalRequest},
    ConcreteRuntimeRel crt w rt →
    ConcreteExternalRequestRel w cReq req →
    cReq.resultKind = kind →
    sourceImpl.call req rt = .ok sResp →
    crt.heap.AddressSpaceBudget reserve →
    cost ≤ reserve →
    ∃ (w' : RefinementWitness) (cResp : ConcreteExternalResponse),
      concreteImpl.call cReq crt = .ok cResp ∧
      ConcreteExternalResponseRel w w' req rt kind cResp sResp ∧
      ClosureAllocationsPersistent w w' ∧
      HeaderCapacityTransport crt.heap cResp.heap w ∧
      OrdinaryPersistenceTransport rt
        (semanticExternalRuntimeAfter req rt sResp) ∧
      cResp.heap.AddressSpaceBudget (reserve - cost) ∧
      extra cReq crt cResp

/-- Uniform paid handler law over all admitted external requests, runtimes,
successful source responses, and invocation reserves. -/
def PaidExternalHandler (admits : ExternalRequest → AbiKind → Prop)
    (concreteImpl : ConcreteExternalImpl) (sourceImpl : ExternalImpl)
    (price : ExternalRequest → RuntimeState → ExternalResponse → Nat)
    (extra : ConcreteExternalRequest → ConcreteRuntimeState →
      ConcreteExternalResponse → Prop) : Prop :=
  ∀ (req : ExternalRequest) (kind : AbiKind) (rt : RuntimeState)
    (sResp : ExternalResponse) (reserve : Nat),
    admits req kind →
    PaidResponseAt req kind concreteImpl sourceImpl rt sResp reserve
      (price req rt sResp) extra

/-- Convenience builder for zero-cost non-allocating effectful handlers whose
concrete and source heaps stay unchanged while `world` and `trace` evolve. -/
theorem PaidResponseAt.ofNonAllocating
    {req : ExternalRequest}
    {concreteImpl : ConcreteExternalImpl} {sourceImpl : ExternalImpl}
    {sResp : ExternalResponse}
    {extra : ConcreteExternalRequest → ConcreteRuntimeState →
      ConcreteExternalResponse → Prop}
    (h : ∀ {crt : ConcreteRuntimeState} {w : RefinementWitness}
      {cReq : ConcreteExternalRequest},
      ConcreteRuntimeRel crt w rt →
      ConcreteExternalRequestRel w cReq req →
      cReq.resultKind = kind →
      sourceImpl.call req rt = .ok sResp →
      ∃ cResp : ConcreteExternalResponse,
        concreteImpl.call cReq crt = .ok cResp ∧
        cResp.heap = crt.heap ∧
        sResp.heap = rt.heap ∧
        sResp.nextLocation = rt.nextLocation ∧
        cResp.world = sResp.world ∧
        ValueRel w kind cResp.value sResp.value ∧
        extra cReq crt cResp) :
    PaidResponseAt req kind concreteImpl sourceImpl rt sResp reserve 0 extra := by
  intro crt w cReq hRt hReq hKind hCall hBudget _
  obtain ⟨cResp, hcCall, hcHeap, hsHeap, hsNext, hWorld, hVal, hExtra⟩ :=
    h hRt hReq hKind hCall
  refine ⟨w, cResp, hcCall, ?_, ClosureAllocationsPersistent.refl w, ?_, ?_, ?_, hExtra⟩
  · refine ⟨.refl w, ?_, hVal, hWorld⟩
    rw [hcHeap]
    exact hRt.heap.auxiliary hsHeap hsNext
  · rw [hcHeap]
    exact HeaderCapacityTransport.refl crt.heap w
  · exact (OrdinaryPersistenceTransport.refl rt).congrAfter hsHeap.symm
  · simpa [hcHeap, Nat.sub_zero] using hBudget

open private NatAddRun.cursorAt from FirBlueprint.Targets.NatAddSpace

/-- Every `PureExternalResultShape` call under the three pure-external handler
laws (`IntegerResultRefines`, `NaturalResultRefines`, `ScalarResultRefines`)
satisfies `PaidResponseAt` with exact cursor displacement `heapCursor + shape.cost`,
derived from the allocator (never from address headroom alone). -/
theorem PaidResponseAt.ofPureShape
    {req : ExternalRequest}
    {concreteImpl : ConcreteExternalImpl} {sourceImpl : ExternalImpl}
    {shape : PureExternalResultShape}
    (hInt : concreteImpl.IntegerResultRefines sourceImpl)
    (hNat : ConcreteExternalImpl.NaturalResultRefines concreteImpl sourceImpl)
    (hScalar : ConcreteExternalImpl.ScalarResultRefines concreteImpl sourceImpl)
    (hKind : kind = shape.resultKind) :
    PaidResponseAt req kind concreteImpl sourceImpl rt (shape.response rt)
      reserve shape.cost
      (fun _ crt cResp => cResp.heap.heapCursor = crt.heap.heapCursor + shape.cost) := by
  intro crt w cReq hRt hReq hReqKind hCall hBudget hFits
  subst hKind
  cases shape with
  | integer i =>
      obtain ⟨heap, address, made, _, _, post, hBudget'⟩ :=
        hRt.invoke_pure_integer_result_refines_of_budget hInt hReq hReqKind hCall hBudget hFits
      have hcCall := hInt hRt hReq hCall made
      obtain ⟨_, _, _, allocated, _, eq⟩ := allocateInteger_decompose _ _ _ _ made
      refine ⟨w.bindInteger rt.nextLocation address i,
        concreteIntegerExternalResponse crt heap address,
        hcCall,
        ⟨post.witnessExtension, post.runtime.heap,
          by simpa only [hReqKind, PureExternalResultShape.response] using post.value,
          post.runtime.world⟩,
        ClosureAllocationsPersistent.bindInteger w rt.nextLocation address i,
        HeaderCapacityTransport.allocateInteger _ _ w _ _ hRt.heap.frontier made,
        semanticIntegerExternalResponse_ordinaryPersistenceTransport _ rt i,
        hBudget', ?_⟩
      change heap.heapCursor = _ + integerAllocationBytes i
      rw [eq]
      exact NatAddRun.cursorAt hRt.heap.frontier allocated
  | natural n =>
      obtain ⟨heap, word, next, made, _, _, post, hBudget', hKeep⟩ :=
        FirTalos.Concrete.ConcreteRuntimeRel.invoke_pure_natural_result_refines_of_budget
          hRt hNat hReq hReqKind hCall hBudget hFits
      have hcCall := hNat hRt hReq hCall made
      refine ⟨next, concreteNaturalExternalResponse crt heap word, hcCall,
        ⟨post.witnessExtension, post.runtime.heap,
          by simpa only [hReqKind, PureExternalResultShape.response] using post.value,
          post.runtime.world⟩,
        hKeep,
        HeaderCapacityTransport.allocateNatural _ _ w _ _ hRt.heap.frontier made,
        semanticNaturalExternalResponse_ordinaryPersistenceTransport _ rt n,
        hBudget', NatAddRun.cursor hRt.heap.frontier made⟩
  | scalar b =>
      have hcCall := hScalar hRt hReq hCall
      refine ⟨w, concreteScalarExternalResponse crt b, hcCall,
        ConcreteRuntimeRel.scalarExternalResponse hRt req b,
        ClosureAllocationsPersistent.refl w, HeaderCapacityTransport.refl crt.heap w,
        semanticScalarExternalResponse_ordinaryPersistenceTransport _ rt b,
        by simpa [PureExternalResultShape.cost, concreteScalarExternalResponse, Nat.sub_zero]
          using hBudget, rfl⟩

/-! ### Paid external evidence & call control -/

/-- Generalization of `Rooted.pureEvidence`: produces `ConcreteExternalCallEvidence`
for an arbitrary paid response law while keeping the exact successor store
`replaceRuntime st (st.host.runtime.applyExternalResponse cReq cResp)` explicit. -/
theorem paidExternalEvidence {lanes : List LaneValue} {vs : Array Value}
    {sResp : ExternalResponse}
    {extra : ConcreteExternalRequest → ConcreteRuntimeState →
      ConcreteExternalResponse → Prop}
    (rel : ConcreteRuntimeRel st.host.runtime w rt)
    (budget : st.host.runtime.heap.AddressSpaceBudget reserve)
    (decoded : decodePhysicalLanes 0 op.signature.params.toList args = .ok lanes)
    (request : ConcreteExternalRequestRel w (concreteExternalRequest op kind lanes.toArray)
      (op.request vs))
    (called : impl.call (op.request vs) rt = .ok sResp)
    (law : PaidResponseAt (op.request vs) kind st.host.externals impl rt sResp reserve cost extra)
    (fits : cost ≤ reserve) :
    let cReq := concreteExternalRequest op kind lanes.toArray
    ∃ next cResp,
      let store := replaceRuntime st (st.host.runtime.applyExternalResponse cReq cResp)
      ConcreteExternalCallEvidence op kind st args rt
        (semanticExternalRuntimeAfter (op.request vs) rt sResp) sResp.value
        w store next (physicalOfLane cResp.value) ∧
      store.host.runtime.heap.AddressSpaceBudget (reserve - cost) ∧
      ConcreteExternalResponseRel w next (op.request vs) rt kind cResp sResp ∧
      extra cReq st.host.runtime cResp := by
  intro cReq
  obtain ⟨next, cResp, hcCall, hRespRel, hKeep, hCap, hOrd, hBudget', hExtra⟩ :=
    law rel request rfl called budget fits
  obtain ⟨hStep, _, hRt', hVal'⟩ :=
    externalStep_of_refines op kind st args lanes vs w rt impl next cResp sResp
      decoded rel request hcCall called hRespRel
  have hExt := hRespRel.witnessExtension
  refine ⟨next, cResp, ⟨hStep, hExt, hRt', rfl, hVal', rfl,
    ⟨rfl, hExt.closureDispatch, rfl, hExt.closureDescriptors⟩,
    WitnessTransport.ofExtension hExt, hKeep, hCap, hOrd, rfl, rfl, rfl⟩,
    hBudget', hRespRel, hExtra⟩

/-- Generalization of `Rooted.callEvidence`: discharges `ConcreteStructuredExternalCallControl`
from `PaidResponseAt` using only directional `kindsRefine` (via `decodeRequest`),
preserving installed `externals` and exposing the exact `applyExternalResponse` store. -/
theorem paidCallEvidence
    {site : ExternalCallShape ctx impl rt env decl after val}
    {imp labels joins frames remainder rest targetFrames callIndex resultIndex s}
    {extra : ConcreteExternalRequest → ConcreteRuntimeState →
      ConcreteExternalResponse → Prop}
    (ready : ConcreteStructuredExternalCallControl program ctx sym fn target hosts impl
      site op kind imp labels tail joins frames st locals remainder rest targetFrames w args
      callIndex resultIndex s physical)
    (frame : ConcreteBudgetedPureExternalFrame fn impl reserve rt env st locals w)
    (law : PaidResponseAt (declarationExternalRequest site.declaration site.semanticArgs)
      site.resultKind st.host.externals impl rt site.response reserve cost extra)
    (fits : cost ≤ reserve) :
    ∃ store next word cReq cResp,
      ConcreteExternalCallEvidence op kind st args rt after val w store next word ∧
      ConcreteBudgetedPureExternalFrame fn impl (reserve - cost) after env store locals next ∧
      cReq.name = op.name ∧
      cReq.paramTypes = op.paramTypes ∧
      cReq.resultType = op.resultType ∧
      cReq.resultKind = kind ∧
      ConcreteExternalRequestRel w cReq (op.request site.semanticArgs) ∧
      ConcreteExternalResponseRel w next (op.request site.semanticArgs) rt kind cResp site.response ∧
      store.host.runtime = st.host.runtime.applyExternalResponse cReq cResp ∧
      extra cReq st.host.runtime cResp := by
  obtain ⟨lanes, decoded, request⟩ := ready.decodeRequest
  have hKind : kind = site.resultKind := by
    have eq := congrArg (fun results : Array AbiKind => results[0]?) ready.resultSignature
    simpa [ready.parameterSignature] using eq.symm
  have name := ready.operationName.symm.trans ready.operationMatches.name
  have same : op.request site.semanticArgs =
      declarationExternalRequest site.declaration site.semanticArgs := by
    simp [FirTalos.ExternalOperation.request, declarationExternalRequest, ready.operationName,
      name, ready.operationMatches.paramTypes, ready.operationMatches.resultType]
  have ok : impl.call (op.request site.semanticArgs) rt = .ok site.response := by
    rw [same]
    exact site.semanticCalled
  have lawOp : PaidResponseAt (op.request site.semanticArgs) kind st.host.externals impl
      rt site.response reserve cost extra := by
    rw [same, hKind]
    exact law
  obtain ⟨next, cResp, evidence, budget', respRel, hExtra⟩ :=
    paidExternalEvidence ready.callerStateRelated.1 frame.1.2 decoded request ok lawOp fits
  have call : ConcreteExternalCallEvidence op kind st args rt after val w
      (replaceRuntime st (st.host.runtime.applyExternalResponse
        (concreteExternalRequest op kind lanes.toArray) cResp))
      next (physicalOfLane cResp.value) := by
    simpa only [site.nextRuntimeEq, site.sourceValueEq, ← same] using evidence
  refine ⟨_, next, physicalOfLane cResp.value,
    concreteExternalRequest op kind lanes.toArray, cResp, call, ⟨⟨frame.1.1, budget'⟩, ?_⟩,
    rfl, rfl, rfl, rfl, request, respRel, rfl, hExtra⟩
  rw [call.externalsPreserved]
  exact frame.2

/-! ### Core reusable paid external binding advance -/

/-- Generalization of `Rooted.pureAdvance` for an arbitrary paid external call
(effectful world/trace updates and/or positive heap allocation `cost ≤ reserve`).

Consumes the exact invocation reserve `reserve` into `reserve - cost` at the
continuation `Focus`, preserves installed `externals`, and exposes the literal
`applyExternalResponse` successor runtime along with any handler-proved `extra`.
Note: `Focus` still carries (and passively preserves) the three legacy pure-law
slots inside `ConcreteBudgetedPureExternalFrame`; `paidExternalAdvance` does not
invoke them to step the external call. -/
theorem paidExternalAdvance
    {extra : ConcreteExternalRequest → ConcreteRuntimeState →
      ConcreteExternalResponse → Prop}
    (site : ExternalCallShape ctx impl rt env decl after val)
    (law : PaidResponseAt (declarationExternalRequest site.declaration site.semanticArgs)
      site.resultKind physical.store.host.externals impl rt site.response reserve cost extra)
    (fits : cost ≤ reserve)
    (aligned : Focus spec impl (sourceCodeState ctx rt env (.let decl tail))
      (.let decl tail) reserve physical) :
    let resumed := sourceCodeState ctx after (bind env decl.fvarId val) tail
    ExecSteps impl 3 (sourceCodeState ctx rt env (.let decl tail)) resumed ∧
    ∃ prefixLength last cReq cResp,
      FinitePath (StructuredWasmStep target.wasmModule hosts.env)
        (prefixLength + 1 + 1) physical last ∧
      Focus spec impl resumed tail (reserve - cost) last ∧
      last.store.host.externals = physical.store.host.externals ∧
      cReq.name = site.name ∧
      cReq.paramTypes = site.declaration.params.map (·.type) ∧
      cReq.resultType = site.declaration.type ∧
      cReq.resultKind = site.resultKind ∧
      last.store.host.runtime =
        physical.store.host.runtime.applyExternalResponse cReq cResp ∧
      (∃ w w',
        ConcreteRuntimeRel physical.store.host.runtime w rt ∧
        ConcreteExternalRequestRel w cReq
          (declarationExternalRequest site.declaration site.semanticArgs) ∧
        ConcreteExternalResponseRel w w'
          (declarationExternalRequest site.declaration site.semanticArgs)
          rt site.resultKind cResp site.response) ∧
      extra cReq physical.store.host.runtime cResp := by
  let s := sourceCodeState ctx rt env (.let decl tail)
  obtain ⟨entry, initial, entryW, facts, st, ls, tape, witness, current, rooted⟩ := aligned
  have hStoreEq : physical.store = st := current.core.core.focus.targetStoreEq
  obtain ⟨args, op, kind, imp, idx, slot, prefixCode, rest, stage', calling, first, path, ready⟩ :=
    current.core.core.focus.advance_external_stage_of_shape spec site spec.localsAligned
  have hKind : kind = site.resultKind := by
    have eq := congrArg (fun results : Array AbiKind => results[0]?) ready.resultSignature
    simpa [ready.parameterSignature] using eq.symm
  have hOpName : op.name = site.name := ready.operationName
  have hOpParams : op.paramTypes = site.declaration.params.map (·.type) :=
    ready.operationMatches.paramTypes
  have hOpRes : op.resultType = site.declaration.type :=
    ready.operationMatches.resultType
  have hDeclName : site.name = site.declaration.name :=
    ready.operationName.symm.trans ready.operationMatches.name
  have hReqEq : op.request site.semanticArgs =
      declarationExternalRequest site.declaration site.semanticArgs := by
    simp [FirTalos.ExternalOperation.request, declarationExternalRequest,
      hOpName, hOpParams, hOpRes, hDeclName]
  have old := current.core.core.resources
  have lawAtSt : PaidResponseAt (declarationExternalRequest site.declaration site.semanticArgs)
      site.resultKind st.host.externals impl rt site.response reserve cost extra := by
    rw [← hStoreEq]
    exact law
  obtain ⟨store, next, word, cReq, cResp, evidence, frame,
      hcName, hcParams, hcRes, hcKind, hReqRel, hRespRel, hRtAfter, hExtra⟩ :=
    paidCallEvidence ready old.current.budgetedPureExternal lawAtSt fits
  obtain ⟨resume', binding, second, ran, dest⟩ := ready.advance_call evidence
  have scope := old.current.afterExternalCall (stepCost := cost) frame dest.stateRelated evidence
  have compiled : ∀ {locals kind}, supportedLetDeclKind? program locals decl = some kind →
      getLocal ctx decl.fvarId = .ok (.localGet decl.fvarId, kind) := by
    intro locals k accepted
    apply externalNamedResultCompiledForValidation site.valueEq site.declarationFound
      site.declarationExternal site.valueKind site.parameterSignature site.resultCompiled
    simpa only [spec.contextProgram] using accepted
  obtain ⟨_, _, _, _, validated⟩ := current.core.validation.letContinuation compiled
  let bound : ConcreteStructuredValidatedExternalBindOutcome program ctx body sym fn target hosts
      spec impl [] entry initial entryW spec.sourceResultKind none facts (reserve - cost)
      after env val decl.fvarId tail s.joins s.frames store ls ls.values rest physical.frames
      next site.resultKind word slot resume' binding :=
    ⟨rfl, current.contextCaches, ⟨dest, scope, old.suspended⟩, validated, current.frames,
      current.agrees, current.validationAgrees⟩
  have root : ConcreteStructuredValidationAgreesAtRoot spec.sourceResultKind
      bound.agrees bound.frames.validation := rooted
  obtain ⟨finish, _, _, _, restore, _, _, _, code, joins, frames, _⟩ :=
    dest.advance (externals := impl) (module := target.wasmModule) (hostEnv := hosts.env)
  have eq : finish = sourceCodeState ctx after (bind env decl.fvarId val) tail := by
    have a := code.sourceProgramEq
    have b := code.sourceControlEq
    have c := code.sourceEnvEq
    have d := code.sourceRuntimeEq
    cases finish
    simp only [sourceCodeState] at joins frames a b c d
    subst_vars
    rfl
  rw [eq] at restore
  obtain ⟨last, _, write, active, finalRoot, _⟩ := bound.advance_codeAtRoot_of_step root restore
  have hLastStore : last.store = store := active.core.core.focus.targetStoreEq
  refine ⟨.step first (.step second (.step restore (.refl _))), _, last, cReq, cResp,
    (path.trans ran).trans write, focus active finalRoot, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hLastStore, hStoreEq]
    exact evidence.externalsPreserved
  · exact hcName.trans hOpName
  · exact hcParams.trans hOpParams
  · exact hcRes.trans hOpRes
  · exact hcKind.trans hKind
  · rw [hLastStore, hStoreEq]
    exact hRtAfter
  · refine ⟨witness, next, ?_, ?_, ?_⟩
    · rw [hStoreEq]
      exact ready.callerStateRelated.1
    · rw [← hReqEq]
      exact hReqRel
    · rw [← hReqEq, ← hKind]
      exact hRespRel
  · rw [hStoreEq]
    exact hExtra

/-! ### Separating static compiler layout from dynamic successful response -/

/-- Advance a paid external binding by deriving the static `ExternalCallShape`
fields directly from `Focus`'s validated compiler state via
`ExternalSite.currentRows`, separating static layout from the actual successful
response `(read, called)`. -/
theorem paidExternalAdvance_of_rows
    {name : Name} {xs : Array (LCNF.Arg .impure)} {callee : LCNF.Decl .impure}
    {vs : Array Value} {resp : ExternalResponse} {resKind : AbiKind}
    {extra : ConcreteExternalRequest → ConcreteRuntimeState →
      ConcreteExternalResponse → Prop}
    (fap : decl.value = .fap name xs)
    (found : ctx.program.findDecl? name = some callee)
    (ext : ∃ metadata, callee.value = .extern metadata)
    (nonempty : xs.isEmpty = false)
    (resKindEq : Fir.Wasm.letValueKind decl = .ok resKind)
    (dir : ∀ r : ExternalSite.Rows ctx decl name xs callee, r.profile.directional = true)
    (read : evalArgs env xs = .ok vs)
    (called : impl.call (declarationExternalRequest callee vs) rt = .ok resp)
    (law : PaidResponseAt (declarationExternalRequest callee vs) resKind
      physical.store.host.externals impl rt resp reserve cost extra)
    (fits : cost ≤ reserve)
    (aligned : Focus spec impl (sourceCodeState ctx rt env (.let decl tail))
      (.let decl tail) reserve physical) :
    let nextRt := semanticExternalRuntimeAfter (declarationExternalRequest callee vs) rt resp
    let resumed := sourceCodeState ctx nextRt (bind env decl.fvarId resp.value) tail
    ExecSteps impl 3 (sourceCodeState ctx rt env (.let decl tail)) resumed ∧
    ∃ prefixLength last cReq cResp,
      FinitePath (StructuredWasmStep target.wasmModule hosts.env)
        (prefixLength + 1 + 1) physical last ∧
      Focus spec impl resumed tail (reserve - cost) last ∧
      last.store.host.externals = physical.store.host.externals ∧
      cReq.name = name ∧
      cReq.paramTypes = callee.params.map (·.type) ∧
      cReq.resultType = callee.type ∧
      cReq.resultKind = resKind ∧
      last.store.host.runtime =
        physical.store.host.runtime.applyExternalResponse cReq cResp ∧
      (∃ w w',
        ConcreteRuntimeRel physical.store.host.runtime w rt ∧
        ConcreteExternalRequestRel w cReq (declarationExternalRequest callee vs) ∧
        ConcreteExternalResponseRel w w' (declarationExternalRequest callee vs)
          rt resKind cResp resp) ∧
      extra cReq physical.store.host.runtime cResp := by
  have hAligned := aligned
  obtain ⟨_, _, _, _, _, _, _, _, current, _⟩ := aligned
  obtain ⟨r⟩ := ExternalSite.currentRows current fap found ext nonempty
  have hDir := dir r
  simp only [ExternalSite.Profile.directional, ExternalSite.Rows.profile,
    Bool.and_eq_true, beq_iff_eq] at hDir
  obtain ⟨⟨hSame, hRef⟩, hResEq⟩ := hDir
  have hEmitted := r.emittedCompiled
  rw [← hSame] at hEmitted
  have hAnn := r.annotation
  rw [hResEq] at hAnn
  have hResMatch : r.result = resKind := Except.ok.inj (hAnn.symm.trans resKindEq)
  let site : ExternalCallShape ctx impl rt env decl
      (semanticExternalRuntimeAfter (declarationExternalRequest callee vs) rt resp) resp.value :=
    ⟨name, xs, _, _, _, _, hRef, vs, callee, _, resp, r.fap, nonempty, r.found, r.ext, hAnn,
      r.rawCompiled, hEmitted, read, r.sig, r.written, called, rfl, rfl⟩
  have hLawSite : PaidResponseAt (declarationExternalRequest site.declaration site.semanticArgs)
      site.resultKind physical.store.host.externals impl rt site.response reserve cost extra := by
    change PaidResponseAt (declarationExternalRequest callee vs) r.result
      physical.store.host.externals impl rt resp reserve cost extra
    rw [hResMatch]
    exact law
  have hAdv := paidExternalAdvance (extra := extra) (cost := cost) site hLawSite fits hAligned
  simpa only [site, hResMatch] using hAdv

/-! ### Backward compatibility: `Rooted.pureAdvance` via `paidExternalAdvance` -/

/-- Existing `Rooted.pureAdvance` is a direct specialization of
`paidExternalAdvance` + `PaidResponseAt.ofPureShape`, preserving exact cursor
displacement `heapCursor + shape.cost`. -/
theorem pureAdvance_via_paidExternal
    {shape : PureExternalResultShape}
    (site : ExternalCallShape ctx impl rt env decl after val)
    (result : site.resultKind = shape.resultKind)
    (response : site.response = shape.response rt)
    (fits : shape.cost ≤ reserve)
    (aligned : Focus spec impl (sourceCodeState ctx rt env (.let decl tail))
      (.let decl tail) reserve physical) :
    let resumed := sourceCodeState ctx after (bind env decl.fvarId val) tail
    ExecSteps impl 3 (sourceCodeState ctx rt env (.let decl tail)) resumed ∧
    ∃ prefixLength last, FinitePath (StructuredWasmStep target.wasmModule hosts.env)
      (prefixLength + 1 + 1) physical last ∧
      Focus spec impl resumed tail (reserve - shape.cost) last ∧
      last.store.host.externals = physical.store.host.externals ∧
      last.store.host.runtime.heap.heapCursor =
        physical.store.host.runtime.heap.heapCursor + shape.cost := by
  have hAligned := aligned
  obtain ⟨_, _, _, _, _, _, _, _, current, _⟩ := aligned
  have hPure := current.core.core.resources.current.budgetedPureExternal.2
  rw [← current.core.core.focus.targetStoreEq] at hPure
  have hAdv := paidExternalAdvance
    (extra := fun _ crt cResp => cResp.heap.heapCursor = crt.heap.heapCursor + shape.cost)
    (cost := shape.cost) site
    (by
      rw [response]
      exact PaidResponseAt.ofPureShape hPure.1 hPure.2.1 hPure.2.2 result)
    fits hAligned
  obtain ⟨hSrc, len, last, cReq, cResp, hPath, hNext, hExt, _, _, _, _, hRt, _, hCur⟩ := hAdv
  refine ⟨hSrc, len, last, hPath, hNext, hExt, ?_⟩
  rw [hRt]
  exact hCur

/-! ### Continuation return and export lift preserving store predicates -/

/-- Advance a validated `Focus` at `.return id` to a rooted terminal yield,
preserving the physical store literally (`last.store = physical.store`). -/
theorem returnFocus {id : FVarId} {actual : AbiKind}
    (read : lookup env id = some val)
    (compiled : getLocal ctx id = .ok (.localGet id, actual))
    (compat : actual.leanCompatible spec.sourceResultKind = true)
    (typed : SemanticValueAtAbi spec.sourceResultKind val)
    (aligned : Focus spec impl (sourceCodeState ctx rt env (.return id))
      (.return id) reserve physical) :
    ∃ src count last witness,
      ExecSteps impl 1 (sourceCodeState ctx rt env (.return id)) src ∧
      src.runtime = rt ∧
      executeStep impl src = .done (ReturnedObservation rt val) ∧
      FinitePath (StructuredWasmStep target.wasmModule hosts.env) count physical last ∧
      ConcreteStructuredRootedPreciseCodeGlobalOutcomeAt program sym target hosts impl
        spec.sourceResultKind witness src last ∧
      last.store = physical.store := by
  have step := executeStep_source_return impl ctx rt env id val read
  obtain ⟨_, _, _, _, _, _, _, _, related, rooted⟩ := aligned
  obtain ⟨_, _, _, path, next, nextRoot, _⟩ :=
    related.advance_returnPreciseAtRoot_of_step rfl rooted
      (.ret compiled compat (fun eq => Option.some.inj (read.symm.trans eq) ▸ typed)) step
  refine ⟨_, _, _, _, .step step (.refl _), rfl, rfl, path, .returned next nextRoot, ?_⟩
  rw [next.yielded.targetStoreEq, related.core.core.focus.targetStoreEq]

/-- Lift a rooted terminal yield obtained from `Focus` into
`ConcreteExportTerminatesWith` while preserving an arbitrary store predicate
`extra` (e.g., exact cursor displacement or literal concrete trace/world). -/
theorem terminalExport_of_rootedYield {name : String} {count : Nat}
    {src : MachineState} {last : StructuredWasmState Host}
    {witness : RefinementWitness} {params : List Wasm.Value}
    {extra : Wasm.Store Host → Prop}
    (spec : ConcreteSupportedExport program ctx body sym fn target hosts name)
    (arity : params.length = spec.targetFunction.numParams)
    (runtimeEq : src.runtime = after)
    (done : executeStep impl src = .done (ReturnedObservation after val))
    (targetPath : FinitePath (StructuredWasmStep target.wasmModule hosts.env) count
      (concreteStructuredFunctionEntry spec.targetFunction st params) last)
    (terminal : ConcreteStructuredRootedPreciseCodeGlobalOutcomeAt program sym target hosts impl
      spec.sourceResultKind witness src last)
    (hExtra : extra last.store) :
    src.control = .yielded val ∧ src.frames = [] ∧
      ConcreteExportTerminatesWith hosts.env target.wasmModule name st params
        (fun final values =>
          RefinedReturnPost after val spec.sourceResultKind [] final values ∧ extra final) := by
  obtain ⟨control, empty, _⟩ := sourceExecReturned_terminal done
    (show (ReturnedObservation after val).outcome = .returned val from rfl)
  obtain ⟨_, _, _, _, _, _, _, yielded, frames⟩ :=
    terminal.terminalYield_of_control control empty
  have entryPath : FinitePath (StructuredWasmStep target.wasmModule hosts.env) count
      (StructuredWasmState.functionEntry spec.targetFunction st (params ++ [])) last := by
    simpa only [List.append_nil, StructuredWasmState.functionEntry,
      concreteStructuredFunctionEntry, ← arity, List.take_length] using targetPath
  obtain ⟨_, suffix⟩ := yielded.finitePath_halted frames empty
  obtain ⟨bound, runs⟩ := StructuredWasmStep.finitePath_run_of_adapt
    spec.adapted spec.notImport spec.targetFunctionFound (entryPath.trans suffix)
  cases runtimeEq
  refine ⟨control, empty, spec.targetFunctionIndex, spec.exported, bound, fun fuel enough => ?_⟩
  refine ⟨_, _, ?_, yielded.refinedReturnPost [], ?_⟩
  · simpa only [spec.singleResult, List.take_succ_cons, List.take_zero,
      List.append_nil, ← arity, List.drop_length] using runs fuel enough
  · rw [← yielded.targetStoreEq]
    exact hExtra

end FirBlueprint.Targets.Rooted
