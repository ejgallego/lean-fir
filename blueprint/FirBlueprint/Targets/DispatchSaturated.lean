import FirBlueprint.Targets.DispatchTargetIdentity
import FirBlueprint.Targets.DispatchAddress
import FirBlueprint.Targets.DispatchEnumeration
import FirBlueprint.Targets.DispatchFirstHit
import FirBlueprint.Targets.DispatchConsumed
import FirBlueprint.Targets.DispatchSourceEntry
import FirBlueprint.Targets.DispatchCapacity
import FirBlueprint.Targets.DispatchCalleeEnv
import FirBlueprint.Targets.DispatchLocals
import FirBlueprint.Targets.DispatchResolutionData
import FirBlueprint.Targets.UnifiedUnderapplicationDispatch

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos FirTalos.Concrete FirTalos.Correctness

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

variable {context : Fir.Wasm.Context} {decl : LCNF.LetDecl .impure}
  {env : Env} {runtime consumed : RuntimeState}

/-- Execute the callee with the saved caller frame. The callee's
result supplies the continuation value and the entire new runtime.
Its local compiler context may differ from the caller's. -/
theorem saturated_source_result
    {impl : ExternalImpl} {next : RuntimeState} {value : Value}
    {callee : Fir.Wasm.Context} {site : SaturatedClosureCallSite context decl env}
    (r : SaturatedClosureCallResolution context runtime site)
    (take : Fir.LeanIR.Impure.takeClosureApplication runtime r.location =
      .ok (consumed, r.function, r.arity, r.captures))
    (contexts : DeclarationContextsCoherent context callee)
    (result : SourceCodeResult callee impl consumed r.calleeEnv r.calleeCode next value)
    (k : LCNF.Code .impure) :
    SourceCallLetResult context impl runtime env decl k next value := by
  obtain ⟨n, finalEnv, steps⟩ := contexts.sourceCodeResult result
  refine ⟨n + 3, saturated_source_bracket site r take
    (calleeResultEnv := finalEnv) (calleeJoins := []) ?_⟩
  simpa [sourceCodeState, sourceYieldState, withFrameSuffix] using
    (FirTalos.Correctness.ExecSteps.withFrameSuffix steps
      (suffix := [.bind decl.fvarId k env []]))

/-- The remaining induction premise is confined to the actual callee.
Its arguments, index, runtime and store are those *after* the matcher.
The caller derives assembly, dispatch, the return write and its WP.
The postcondition records the callee facts that the caller can reuse. -/
def SaturatedCallee
    {site : SaturatedClosureCallSite context decl env}
    (r : SaturatedClosureCallResolution context runtime site)
    (sm : Fir.Wasm.Module) (target : AdaptedModule) (hosts : FirTalos.Concrete.ResolvedHosts)
    (impl : ExternalImpl) (provider : ConcreteExternalImpl) (consumed : RuntimeState)
    (witness : RefinementWitness) (reserve : Nat)
    (post : RuntimeState → Value → Wasm.Store Host → RefinementWitness → Prop) : Prop :=
  ∀ (start : Wasm.Store Host) (ix : Nat) (args : List Wasm.Value),
    callIndex? sm (.declaration r.function) = some ix →
    ExecutionState provider consumed start witness reserve →
    ConstructorArgumentsRelated witness r.parameterKinds.toList args
      (r.captures ++ site.semanticArgs).toList →
    SemanticEnvAtLocalKinds (semanticParameterLocalKinds r.target.params.toList
      r.parameterKinds.toList) r.calleeEnv →
    args.length = r.parameterKinds.size →
    ∃ callee sf tf next value after nextWitness physical,
      post next value after nextWitness ∧ DeclarationContextsCoherent context callee ∧
      CapacityPreservingSuccessfulDeclaration callee sm sf target.wasmModule hosts.env
        impl consumed next r.calleeEnv r.calleeCode tf ix start after witness nextWitness
        args.reverse site.resultKind value physical

/-- Simulate the compiler's complete saturated dispatch and enclosing
let store. The matcher consumes the closure before argument assembly,
so the callee starts in the resulting store, even for shared closures. -/
theorem compiled_saturated_dispatch
    {program : Fir.LeanIR.ImpureProgram} {caller : LCNF.Code .impure}
    {sm : Fir.Wasm.Module} {sf : Fir.Wasm.Function} {target : AdaptedModule}
    {hosts : FirTalos.Concrete.ResolvedHosts}
    (spec : ConcreteSupportedFunction program context caller sm sf target hosts)
    (site : SaturatedClosureCallSite context decl env)
    (r : SaturatedClosureCallResolution context runtime site)
    {labels : LabelContext} {source : List Fir.Wasm.Instruction} {code : Wasm.Program}
    (compiled : compileLetValue context decl = .ok source)
    (adapted : instructions sm sf labels source = .ok code)
    {facts : ReuseCapacityFacts} {initial : Wasm.Store Host} {locals : Wasm.Locals}
    {provider : ConcreteExternalImpl} {witness : RefinementWitness} {reserve : Nat}
    (related : ReuseCapacityStateRelated facts sf runtime env initial locals witness)
    (state : ExecutionState provider runtime initial witness reserve)
    (aligned : ClosureAllocationsAbiAligned context.program witness)
    (lengths : (functionBindings sf).length = locals.params.length + locals.locals.length)
    (capacity : ∀ l cell, findCell? runtime.heap l = some cell → cell.live = true →
      cell.rc + r.captures.toList.countP
        (fun v => match v with | .object (.heap x) => x == l | _ => false) < UInt32.size)
    (take : Fir.LeanIR.Impure.takeClosureApplication runtime r.location =
      .ok (consumed, r.function, r.arity, r.captures))
    {impl : ExternalImpl}
    {post : RuntimeState → Value → Wasm.Store Host → RefinementWitness → Prop}
    (callee : SaturatedCallee r sm target hosts impl provider consumed witness reserve post)
    (k : LCNF.Code .impure) :
    ∃ next value after, ∃ updated : Wasm.Locals, ∃ index nextWitness,
      post next value after nextWitness ∧
      findFVar? (functionBindings sf) decl.fvarId = some index ∧
      (∀ i, i ≠ index → updated.get i = locals.get i) ∧
      ReuseCapacityCallLetStepSimulates facts (eraseReuseCapacityFact facts decl.fvarId)
        context sf target.wasmModule hosts.env impl decl k code
        runtime next env value initial after locals updated index witness nextWitness := by
  obtain ⟨ci, address, ri, closureFound, resultFound, kindAt, ref, mapped⟩ :=
    saturated_address spec site r related.stateRelated
  have room := saturated_capture_capacity (captures := r.captures) r.cellFound r.cellLive (.of_bound capacity)
  obtain ⟨cases, generated⟩ := saturated_enumeration (closureIndex := ci)
    spec site r compiled adapted state.related state.tables.dispatch state.tables.descriptors.symm
    mapped room take
  obtain ⟨before, selected, suffix, splitEq, misses, hit, identity⟩ :=
    saturated_first_match site r cases generated state.related state.tables.dispatch
      state.tables.descriptors.symm mapped
  obtain ⟨application, captureKinds, snapshot, appRel, _, transport, middle⟩ :=
    saturated_hit_state state r mapped room take selected hit identity
  have live : FirTalos.Concrete.StateRelated sf consumed env selected.nextStore locals witness :=
    ⟨middle.related, middle.clear, related.stateRelated.2.2⟩
  have member : selected ∈ cases := by rw [splitEq]; simp
  obtain ⟨ix, argCode, args, indexEq, assembly, argsRel, body⟩ :=
    r.candidateArguments_of_identity site spec aligned closureFound ref generated member identity
      resultFound snapshot appRel live live.clearFailure
  obtain ⟨typed, count⟩ := saturated_arguments_env r argsRel
  obtain ⟨ctx, calleeFn, tf, next, value, after, nextWitness, physical, claimed, contexts, run⟩ :=
    callee selected.nextStore ix args indexEq middle argsRel typed count
  obtain ⟨updated, wrote, _, frame⟩ :=
    resultLocal_set?_total (locals := locals) physical
      (by rw [← lengths]; exact findFVar?_lt_length resultFound)
  have step := saturated_source_result r take contexts run.successful.sourceResult k
  have dispatch := instructions_compileClosureDispatch _ generated closureFound resultFound
  rw [closure_site_compiledCode site compiled] at adapted
  rw [adapted] at dispatch
  refine ⟨next, value, after, updated, ri, nextWitness, claimed, resultFound, frame, ?_⟩
  rw [Except.ok.inj dispatch, splitEq]
  exact ReuseCapacityCallLetStepSimulates.ofSaturatedClosureDeclarationConsumed
    before selected suffix step related resultFound kindAt ref spec.hostsSatisfy misses
    (by simp [hit]) transport assembly body run wrote

/-- From two observed source steps, identify the precise matcher
obligation in the whole selected table. Its presence and the absence of
a directional ABI mismatch supply the resolution and the exact consumed
state for the caller simulation. -/
theorem reconstructed_saturated_dispatch
    {program : Fir.LeanIR.ImpureProgram} {caller : LCNF.Code .impure}
    {sm : Fir.Wasm.Module} {sf : Fir.Wasm.Function} {target : AdaptedModule}
    {hosts : FirTalos.Concrete.ResolvedHosts}
    (spec : ConcreteSupportedFunction program context caller sm sf target hosts)
    {s t : MachineState} {body : LCNF.Code .impure}
    {labels : LabelContext} {source : List Fir.Wasm.Instruction} {code : Wasm.Program}
    (call : ReconstructedCall context decl source s t body)
    (adapted : instructions sm sf labels source = .ok code)
    {facts : ReuseCapacityFacts} {initial : Wasm.Store Host} {locals : Wasm.Locals}
    {provider : ConcreteExternalImpl} {witness : RefinementWitness} {reserve : Nat}
    (related : ReuseCapacityStateRelated facts sf s.runtime s.env initial locals witness)
    (state : ExecutionState provider s.runtime initial witness reserve)
    (aligned : ClosureAllocationsAbiAligned context.program witness)
    (paramLen : locals.params.length = sf.params.size)
    (localLen : locals.locals.length = sf.locals.size) :
    ∃ site : SaturatedClosureCallSite context decl s.env, ∃ d ks fixed,
      d ∈ (context.closureCandidates?.getD context.program.decls).toList ∧
      d.value = .code body ∧
      declarationParameterKinds? context.program d = some ks ∧
      fixed + site.argumentKinds.size = ks.size ∧
      ((∃ branch, ([.localGet site.closureId, .call (.runtime (.closureMatches d.name ks.size fixed))],
        branch) ∈ (context.closureCandidates?.getD context.program.decls).toList.flatMap
          (compileClosureCandidatesForTarget context.program decl.fvarId site.closureId
            site.resultKind site.argumentCode site.argumentKinds)) →
        ¬ CallGap site d (ks.extract fixed ks.size) →
        ∃ r : SaturatedClosureCallResolution context s.runtime site,
          r.calleeCode = body ∧ r.calleeEnv = t.env ∧
          ∀ (impl : ExternalImpl) (k : LCNF.Code .impure) (post : RuntimeState → Value → Wasm.Store Host → RefinementWitness → Prop),
          (∀ l cell, findCell? s.runtime.heap l = some cell → cell.live = true →
            cell.rc + r.captures.toList.countP
              (fun v => match v with | .object (.heap x) => x == l | _ => false) < UInt32.size) →
          SaturatedCallee r sm target hosts impl provider t.runtime witness reserve post →
          ∃ next value after, ∃ updated : Wasm.Locals, ∃ index nextWitness,
            post next value after nextWitness ∧
            findFVar? (functionBindings sf) decl.fvarId = some index ∧
            (∀ i, i ≠ index → updated.get i = locals.get i) ∧
            ReuseCapacityCallLetStepSimulates facts (eraseReuseCapacityFact facts decl.fvarId)
              context sf target.wasmModule hosts.env impl decl k code
              s.runtime next s.env value initial after locals updated index witness nextWitness) := by
  have saved := call
  obtain ⟨site, _, _, arity, caps, d, ks, _, _, _, _, selected, internal, params,
    arityEq, strict, sat, _, iff⟩ := call
  subst arity
  refine ⟨site, d, ks, caps.size, selected, internal, params, sat, ?_⟩
  intro matcher noGap
  have unique : context.program.NamesUnique := spec.contextProgram.symm ▸ spec.programNamesUnique
  obtain ⟨r⟩ := iff.mpr ((callRefinement_iff_dispatch_matcher_without_gap site unique
    selected params strict sat).mpr ⟨matcher, noGap⟩)
  obtain ⟨take, bodyEq, envEq, dispatch⟩ := reconstructed_consumption saved site r
  have compiled : compileLetValue context decl = .ok source := by
    rw [← dispatch]
    simp [compileLetValue, letValueKind, site.valueEq, site.kindEq, site.closureCompiled,
      site.argumentsCompiled, site.nonempty, Bind.bind, Except.bind, pure, Except.pure]
  exact ⟨r, bodyEq, envEq, fun _ k _ bound callee =>
    compiled_saturated_dispatch spec site r compiled adapted related state aligned
      (by simp [functionBindings, paramLen, localLen]) bound take callee k⟩

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
