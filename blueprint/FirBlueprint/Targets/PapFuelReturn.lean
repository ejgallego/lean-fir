import FirBlueprint.Targets.PapFuelRows
import FirBlueprint.Targets.PapResumeReturn
import FirBlueprint.Targets.PapFuelBody

open FirTalos FirTalos.Concrete FirTalos.Correctness
open Fir.Wasm.Concrete
open Lean Lean.Compiler Fir.Wasm Fir.LeanIR.Impure
open Fir.LeanIR (ImpureProgram)

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets


variable {context : Fir.Wasm.Context} {decl : LCNF.LetDecl .impure}
  {env : Env} {runtime : RuntimeState}

/-- Interpreter depth for a successful projection. Read the matcher's
identity from the source rows, without running any host operation. -/
def projectionDepth (fn : Name) (arity fixed : Nat)
    (rows : List (List Fir.Wasm.Instruction × List Fir.Wasm.Instruction)) : Nat :=
  min rows.length (rows.findIdx (matchesClosureRow fn arity fixed) + 1) + 2

/-- Two versions of a compiled projection in one adapted module. Both
resume the same continuation, with the same store and local bindings.
The interpreter budget at resumption is unchanged. The threshold
difference counts exactly the removed tests preceding the first hit. -/
def DispatchFuel
    (site : SaturatedClosureCallSite context decl env)
    (r : SaturatedClosureCallResolution context runtime site)
    (sm : Fir.Wasm.Module) (sf : Fir.Wasm.Function) (labels : LabelContext)
    (m : Wasm.Module) (hosts : FirTalos.Concrete.ResolvedHosts)
    (names : Array Name) (code : Wasm.Program)
    (impl : ExternalImpl) (k : LCNF.Code .impure)
    (st : Wasm.Store Host) (locals : Wasm.Locals)
    (post : RuntimeState → Value → Wasm.Store Host → RefinementWitness → Prop) : Prop :=
  ∃ ci ri addr source short next value final updated w' physical,
    ∃ cs : List (ClosureCandidateCase sm sf labels m hosts.spec st site.closureId ci addr),
    let keep := fun c : ClosureCandidateCase sm sf labels m hosts.spec st site.closureId ci addr =>
      names.contains c.function
    let small := cs.filter keep
    let dropped := ((cs.take (testedCount cs)).filter (fun c => !keep c)).length
    let depth := fun xs => testedCount xs + 2
    let rows := context.program.decls.toList.flatMap
      (compileClosureCandidatesForTarget context.program decl.fvarId site.closureId
        site.resultKind site.argumentCode site.argumentKinds)
    let budget := projectionDepth r.function r.arity r.captures.size
    rows = cs.map (·.source) ∧
    depth cs = budget rows ∧ depth small = budget (rows.filter (keepRow names)) ∧
    compileLetValue {context with
      closureCandidates? := some (context.program.decls.filter fun d => names.contains d.name)} decl = .ok source ∧
    instructions sm sf labels source = .ok short ∧
    code = resolvedClosureCandidateChain cs ++ [.localGet ri] ∧
    short = resolvedClosureCandidateChain small ++ [.localGet ri] ∧
    cs.find? (fun c => c.matched != 0) = small.find? (fun c => c.matched != 0) ∧
    0 < testedCount small ∧ depth cs = depth small + dropped ∧
    post next value final w' ∧
    SourceCallLetResult context impl runtime env decl k next value ∧
    findFVar? (functionBindings sf) decl.fvarId = some ri ∧
    locals.set? ri physical = some updated ∧
    (∀ i, i ≠ ri → updated.get i = locals.get i) ∧
    PhysicalValueRel w' site.resultKind physical value ∧
    FirTalos.Concrete.StateRelated sf next (Fir.LeanIR.Impure.bind env decl.fvarId value)
      final updated w' ∧
    ∀ rest fuel,
      let resumes := fun tape n =>
        Wasm.exec fuel m st locals (tape ++ .localSet ri :: rest) hosts.env =
          if n ≤ fuel then Wasm.exec fuel m final updated rest hosts.env else .OutOfFuel
      resumes code (depth cs) ∧ resumes short (depth small)

/-- Exact Talos execution from the live projection site. Matching consumes
one level per candidate and the selected body consumes two more. -/
theorem projection_dispatch_fuel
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
    (capturesLive : ∀ l, Value.object (.heap l) ∈ r.captures.toList →
      ∃ c, findCell? runtime.heap l = some c ∧ c.live = true)
    {id : FVarId} (body : r.calleeCode = .return id)
    (safe : ProjectionSafe r id)
    (impl : ExternalImpl) (k : LCNF.Code .impure) :
    ∃ next,
      Fir.LeanIR.Impure.takeClosureApplication runtime r.location =
        .ok (next, r.function, r.arity, r.captures) ∧
      next.nextLocation = runtime.nextLocation ∧ next.globals = runtime.globals ∧
      next.trace = runtime.trace ∧ next.world = runtime.world ∧
      DispatchFuel site r sm sf labels target.wasmModule hosts (targets context.program)
        code impl k initial locals
        (fun final value after w => final = next ∧ lookup r.calleeEnv id = some value ∧
          w = witness ∧ ExecutionState provider final after w reserve) := by
  obtain ⟨consumed, take, cursor, globals, trace, world⟩ := saturated_take_safe r owned capturesLive
  have kept := (origin r.location r.cell r.function r.arity r.captures
    r.cellFound r.cellLive r.cellObjectEq).1
  have wp := projection_saturated_callee spec r caches body safe impl provider consumed witness reserve

  let names := targets context.program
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
  obtain ⟨ix, argCode, indexEq, argAdapted, bodyEq⟩ :=
    r.candidateBody_of_identity site spec generated member identity resultFound
  obtain ⟨args, assembly, argsRel⟩ := r.argumentsAssembly spec aligned closureFound read
    argAdapted snapshot appRel live live.clearFailure
  have reads := projection_arg_reads spec site r aligned argAdapted appRel
  obtain ⟨typed, count⟩ := saturated_arguments_env r argsRel
  obtain ⟨callee, fn, tf, next, value, final, w', physical, claimed, contexts, run⟩ :=
    wp chosen.nextStore ix args indexEq middle argsRel typed count
  have declWP := run.successful.body
  rw [body] at declWP
  obtain ⟨updated, wrote, stored, other⟩ := resultLocal_set?_total (locals := locals) physical
    (by rw [← lengths]; exact findFVar?_lt_length resultFound)
  have threshold := projection_body_threshold declWP run.successful.notImport
    run.successful.functionFound assembly reads wrote
  rw [← bodyEq] at threshold
  have same := locals_values_of_set? wrote
  have regular := exec_first_match cs before chosen suffix split read
    spec.hostsSatisfy related.clearFailure zero hit threshold same
  have retain : names.contains chosen.function = true := by rw [name]; exact kept
  have filtered := exec_first_match (cs.filter fun c => names.contains c.function)
    (before.filter fun c => names.contains c.function) chosen
    (suffix.filter fun c => names.contains c.function)
    (by rw [split, List.filter_append, List.filter_cons_of_pos (by exact retain)])
    read spec.hostsSatisfy related.clearFailure
    (fun c h => zero c (List.mem_of_mem_filter h)) hit threshold same
  have full := instructions_compileClosureDispatch cs generated closureFound resultFound
  rw [closure_site_compiledCode site compiled] at adapted
  have fullEq := Except.ok.inj (adapted.symm.trans full)
  rw [ordinary, Option.getD_none] at generated
  have small := instructions_compileClosureDispatch_filteredCases (ctx := context) cs rfl
    generated (keepRow_matcher names site.closureId)
    (closureCandidateRows_filtered_eq_filter_keepRow _ names _ _ _ _ _) closureFound resultFound
  have tests := closureCandidates_testedCount_eq_filter_add_dropped_of_refines cs state.related
    state.tables.dispatch state.tables.descriptors.symm mapped r.cellFound r.cellLive r.cellObjectEq kept
  have bigRank := closureCandidates_testedCount_eq_min_findIdx_matchesClosureRow cs
    state.related state.tables.dispatch state.tables.descriptors.symm mapped
    r.cellFound r.cellLive r.cellObjectEq
  have smallRank := closureCandidates_filter_testedCount_eq_min_findIdx_matchesClosureRow names cs
    state.related state.tables.dispatch state.tables.descriptors.symm mapped
    r.cellFound r.cellLive r.cellObjectEq
  have repr := run.successful.valueRelated
  have result := contexts.sourceCodeResult run.successful.sourceResult
  refine ⟨consumed, take, cursor, globals, trace, world, ci, ri, addr, _, _, next,
    value, final, updated, w', physical, cs, generated, ?_, ?_,
    compileLetValue_selectSite names site, small,
    fullEq, rfl, first.trans second.symm, ?_, ?_, claimed,
    saturated_source_result r take ⟨rfl, rfl⟩ result k,
    resultFound, wrote, other, repr, related.bindAfterTransport run.witnessTransport
      run.successful.runtimeRelated run.successful.failureClear resultFound kindAt repr wrote, ?_⟩
  · dsimp only [projectionDepth]
    rw [generated, List.length_map, bigRank]
  · dsimp only [projectionDepth]
    rw [generated, smallRank]
  · rw [split, List.filter_append, List.filter_cons_of_pos (by exact retain)]
    rw [testedCount_append_cons_of_prefix_zero _ _ _
      (fun c h => zero c (List.mem_of_mem_filter h)) (by simp [hit])]
    exact Nat.zero_lt_succ _
  · dsimp only [names] at tests ⊢
    omega
  · intro rest fuel
    rw [fullEq]
    exact ⟨exec_threshold_resume regular stored rest fuel,
      exec_threshold_resume filtered stored rest fuel⟩

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets
