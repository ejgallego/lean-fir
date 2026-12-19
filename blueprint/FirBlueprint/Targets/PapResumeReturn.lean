import FirBlueprint.Targets.DispatchTakeTotal
import FirBlueprint.Targets.PapResumeDirect
import FirBlueprint.Targets.PapResumeProjection
import FirBlueprint.Targets.PapResumeSelected
import FirBlueprint.Targets.PapResumePaths
import FirBlueprint.Targets.PapResumeAssembly
import FirBlueprint.Targets.PapResumeIndex
import FirBlueprint.Targets.PapPathReachable

open FirTalos FirTalos.Concrete FirTalos.Correctness
open Fir.Wasm.Concrete
open Lean Lean.Compiler Fir.Wasm Fir.LeanIR.Impure
open Fir.LeanIR (ImpureProgram)

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets


variable {context : Fir.Wasm.Context} {decl : LCNF.LetDecl .impure}
  {env : Env} {runtime consumed : RuntimeState}

/-- Both compiled values, followed by the enclosing let write, resume
at the same continuation in the same store and locals. The indices
count actual tests of the two resolved candidate chains. -/
def DispatchReturn
    (site : SaturatedClosureCallSite context decl env)
    (sm : Fir.Wasm.Module) (sf : Fir.Wasm.Function) (labels : LabelContext)
    (m : Wasm.Module) (hosts : FirTalos.Concrete.ResolvedHosts)
    (names : Array Name) (code : Wasm.Program)
    (impl : ExternalImpl) (rt : RuntimeState) (k : LCNF.Code .impure)
    (st : Wasm.Store Host) (locals : Wasm.Locals)
    (post : RuntimeState → Value → Wasm.Store Host → RefinementWitness → Prop) : Prop :=
  ∃ ci ri addr source short next value final updated w' physical work,
    ∃ cs : List (ClosureCandidateCase sm sf labels m hosts.spec st site.closureId ci addr),
    let keep := fun c : ClosureCandidateCase sm sf labels m hosts.spec st site.closureId ci addr =>
      names.contains c.function
    let small := cs.filter keep
    let dropped := ((cs.take (testedCount cs)).filter (fun c => !keep c)).length
    let steps := fun xs => 4 * testedCount xs + work + 2
    compileLetValue {context with
      closureCandidates? := some (context.program.decls.filter fun d => names.contains d.name)} decl = .ok source ∧
    instructions sm sf labels source = .ok short ∧
    code = resolvedClosureCandidateChain cs ++ [.localGet ri] ∧
    short = resolvedClosureCandidateChain small ++ [.localGet ri] ∧
    cs.find? (fun c => c.matched != 0) = small.find? (fun c => c.matched != 0) ∧
    0 < testedCount small ∧ steps cs = steps small + 4 * dropped ∧
    post next value final w' ∧
    SourceCallLetResult context impl rt env decl k next value ∧
    findFVar? (functionBindings sf) decl.fvarId = some ri ∧
    locals.set? ri physical = some updated ∧
    (∀ i, i ≠ ri → updated.get i = locals.get i) ∧
    PhysicalValueRel w' site.resultKind physical value ∧
    FirTalos.Concrete.StateRelated sf next (Fir.LeanIR.Impure.bind env decl.fvarId value)
      final updated w' ∧
    ∀ rest frames,
      let path := fun tape n => FinitePath (StructuredWasmStep m hosts.env) n
        ⟨st, .running locals (tape ++ .localSet ri :: rest), frames⟩
        ⟨final, .running updated rest, frames⟩
      path code (steps cs) ∧ path short (steps small)

/-- A single callee result suffices for both tapes. This compares
dispatch in a fixed module, with a filter retaining the live name. -/
theorem structured_dispatch
    {program : Fir.LeanIR.ImpureProgram} {caller : LCNF.Code .impure}
    {sm : Fir.Wasm.Module} {sf : Fir.Wasm.Function} {target : AdaptedModule}
    {hosts : FirTalos.Concrete.ResolvedHosts}
    (spec : ConcreteSupportedFunction program context caller sm sf target hosts)
    (site : SaturatedClosureCallSite context decl env)
    (r : SaturatedClosureCallResolution context runtime site)
    {labels : LabelContext} {source : List Fir.Wasm.Instruction} {code : Wasm.Program}
    (compiled : compileLetValue context decl = .ok source)
    (adapted : instructions sm sf labels source = .ok code)
    {initial : Wasm.Store Host} {locals : Wasm.Locals}
    {provider : ConcreteExternalImpl} {witness : RefinementWitness} {reserve : Nat}
    (related : FirTalos.Concrete.StateRelated sf runtime env initial locals witness)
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
    (ordinary : context.closureCandidates? = none)
    (names : Array Name) (kept : names.contains r.function = true)
    (callee : StructuredCallee r sm target.wasmModule hosts.env impl provider
      consumed witness reserve post)
    (k : LCNF.Code .impure) :
    DispatchReturn site sm sf labels target.wasmModule hosts names code
      impl runtime k initial locals post := by
  obtain ⟨ci, addr, ri, closureFound, resultFound, kindAt, read, mapped⟩ :=
    saturated_address spec site r related
  have room := saturated_capture_capacity (captures := r.captures) r.cellFound r.cellLive (.of_bound capacity)
  obtain ⟨cs, generated⟩ := saturated_enumeration (closureIndex := ci)
    spec site r compiled adapted state.related state.tables.dispatch state.tables.descriptors.symm
    mapped room take
  obtain ⟨chosen, first, second, member, hit, name, _, _, identity, before, suffix, split, zero⟩ :=
    papResume_selected_exists_filtered site r cs generated state.related state.tables.dispatch
      state.tables.descriptors.symm mapped kept
  obtain ⟨application, captureKinds, snapshot, appRel, _, _, middle⟩ :=
    saturated_hit_state state r mapped room take chosen hit identity
  have live : FirTalos.Concrete.StateRelated sf consumed env chosen.nextStore locals witness :=
    ⟨middle.related, middle.clear, related.2.2⟩
  obtain ⟨ix, argCode, args, indexEq, _, argsRel, assemble⟩ :=
    papResumeAssembly_withFrames (frames := []) site r spec aligned closureFound read generated
      member identity resultFound snapshot appRel live live.clearFailure
  obtain ⟨internal, fn, found, arity, single⟩ :=
    saturatedClosure_targetFunction_of_supportedFunction spec r indexEq
  obtain ⟨typed, count⟩ := saturated_arguments_env r argsRel
  obtain ⟨next, value, final, w', physical, tail, n, claimed, result, transport,
      runtimeRel, noFailure, repr, run⟩ :=
    callee chosen.nextStore ix fn args indexEq found middle argsRel typed count arity
  obtain ⟨updated, wrote, stored, other⟩ := resultLocal_set?_total (locals := locals) physical
    (by rw [← lengths]; exact findFVar?_lt_length resultFound)
  have reset : {updated with values := locals.values} = updated := by
    have same := locals_set?_with_values locals.values wrote
    exact Option.some.inj (same.symm.trans wrote)
  have call := call_and_store internal found (count.trans arity.symm) single run wrote [] []
  rw [reset] at call
  have body := assemble.trans call
  have full := instructions_compileClosureDispatch cs generated closureFound resultFound
  rw [closure_site_compiledCode site compiled] at adapted
  have fullEq := Except.ok.inj (adapted.symm.trans full)
  rw [ordinary, Option.getD_none] at generated
  have small := instructions_compileClosureDispatch_filteredCases (ctx := context) cs rfl
    generated (keepRow_matcher names site.closureId)
    (closureCandidateRows_filtered_eq_filter_keepRow _ names _ _ _ _ _) closureFound resultFound
  have tests := closureCandidates_testedCount_eq_filter_add_dropped_of_refines cs state.related
    state.tables.dispatch state.tables.descriptors.symm mapped r.cellFound r.cellLive r.cellObjectEq kept
  refine ⟨ci, ri, addr, _, _, next, value, final, updated, w', physical, argCode.length + (n + 2),
    cs, compileLetValue_selectSite names site, small, fullEq, rfl, first.trans second.symm,
    ?_, ?_, claimed, saturated_source_result r take ⟨rfl, rfl⟩ result k,
    resultFound, wrote, other, repr, related.bindAfterTransport transport runtimeRel
      noFailure resultFound kindAt repr wrote, ?_⟩
  · rw [split, List.filter_append, List.filter_cons_of_pos (by simpa [name] using kept)]
    rw [testedCount_append_cons_of_prefix_zero _ _ _
      (fun c h => zero c (List.mem_of_mem_filter h)) (by simp [hit])]
    exact Nat.zero_lt_succ _
  · dsimp only
    omega
  · intro rest frames
    have paths := resume_paths cs (fun c => names.contains c.function) before chosen suffix
      split (by rw [name]; exact kept) read spec.hostsSatisfy related.clearFailure
      zero hit body stored rest frames
    rw [reset] at paths
    simpa only [fullEq, List.append_assoc, List.singleton_append] using paths



/-- With a projection body, the call needs no independent callee
execution hypothesis. Liveness and the reference count justify the
take. Origin supplies the selected name. -/
theorem projection_dispatch_return
    {program : Fir.LeanIR.ImpureProgram} {caller : LCNF.Code .impure}
    {sm : Fir.Wasm.Module} {sf : Fir.Wasm.Function} {target : AdaptedModule}
    {hosts : FirTalos.Concrete.ResolvedHosts}
    (spec : ConcreteSupportedFunction program context caller sm sf target hosts)
    (site : SaturatedClosureCallSite context decl env)
    (r : SaturatedClosureCallResolution context runtime site)
    {labels : LabelContext} {source : List Fir.Wasm.Instruction} {code : Wasm.Program}
    (compiled : compileLetValue context decl = .ok source)
    (adapted : instructions sm sf labels source = .ok code)
    {initial : Wasm.Store Host} {locals : Wasm.Locals}
    {provider : ConcreteExternalImpl} {witness : RefinementWitness} {reserve : Nat}
    (related : FirTalos.Concrete.StateRelated sf runtime env initial locals witness)
    (state : ExecutionState provider runtime initial witness reserve)
    (aligned : ClosureAllocationsAbiAligned context.program witness)
    (lengths : (functionBindings sf).length = locals.params.length + locals.locals.length)
    (capacity : ∀ l cell, findCell? runtime.heap l = some cell → cell.live = true →
      cell.rc + r.captures.toList.countP
        (fun v => match v with | .object (.heap x) => x == l | _ => false) < UInt32.size)
    (ordinary : context.closureCandidates? = none)
    (origin : ClosureHeap (ClosureOrigin context.program (targets context.program)) runtime.heap)
    (caches : context.cachedDeclarations = cachedDeclarationNames context.program)
    (owned : 0 < r.cell.rc ∨ r.cell.persistent = true)
    (live : ∀ l, Value.object (.heap l) ∈ r.captures.toList →
      ∃ c, findCell? runtime.heap l = some c ∧ c.live = true)
    {id : FVarId} (body : r.calleeCode = .return id)
    (safe : ProjectionSafe r id)
    (impl : ExternalImpl) (k : LCNF.Code .impure) :
    ∃ next,
      Fir.LeanIR.Impure.takeClosureApplication runtime r.location =
        .ok (next, r.function, r.arity, r.captures) ∧
      next.nextLocation = runtime.nextLocation ∧ next.globals = runtime.globals ∧
      next.trace = runtime.trace ∧ next.world = runtime.world ∧
      DispatchReturn site sm sf labels target.wasmModule hosts (targets context.program)
        code impl runtime k initial locals
        (fun final value after w => final = next ∧ lookup r.calleeEnv id = some value ∧
          w = witness ∧ ExecutionState provider final after w reserve) := by
  obtain ⟨next, take, cursor, globals, trace, world⟩ := saturated_take_safe r owned live
  have kept := (origin r.location r.cell r.function r.arity r.captures
    r.cellFound r.cellLive r.cellObjectEq).1
  have wp := projection_saturated_callee spec r caches body safe impl provider next witness reserve
  exact ⟨next, take, cursor, globals, trace, world,
    structured_dispatch spec site r compiled adapted related state aligned lengths capacity take
      ordinary _ kept (projection_structured_of_wp r body wp) k⟩


end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets
