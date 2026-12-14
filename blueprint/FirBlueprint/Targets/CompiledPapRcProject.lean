import FirBlueprint.Targets.CompiledPapRcCall
import FirBlueprint.Targets.ReturnProjectionCallee
import FirBlueprint.Targets.ApplyResolution
import FirBlueprint.Targets.ApplySource
import FirBlueprint.Targets.ApplyPosition

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos FirTalos.Concrete FirTalos.Correctness

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

/-- A generated PAP followed by checked ownership operations and a
saturated projection reaches the continuation in five source steps
plus the schedule. The sole allocation is the PAP. A shared parent
keeps its remaining owners and the captures gain their exact counts. -/
theorem compiledPap_rc_project
    {program : Fir.LeanIR.ImpureProgram} {context : Fir.Wasm.Context}
    {sourceCode : LCNF.Code .impure} {sm : Fir.Wasm.Module} {sf : Fir.Wasm.Function}
    {module : AdaptedModule} {hosts : FirTalos.Concrete.ResolvedHosts}
    (spec : ConcreteSupportedFunction program context sourceCode sm sf module hosts)
    {labels : LabelContext} {target : LCNF.Decl .impure} {pap : LCNF.LetDecl .impure}
    {env : Env} {fixed : Array (LCNF.Arg .impure)} {captures : Array Value}
    {provider : ConcreteExternalImpl} {runtime : RuntimeState}
    {initial : Wasm.Store Host} {locals : Wasm.Locals} {witness : RefinementWitness}
    {papKind : AbiKind} {fields : Array AbiKind} {reserve : Nat}
    {steps : List (Bool × Nat)} {owners : Nat} {k : LCNF.Code .impure} {code : Wasm.Program}
    (producer : pap.value = .pap target.name fixed)
    (targetFound : context.program.findDecl? target.name = some target)
    (kindEq : checkedAbiKind pap.type = .ok papKind)
    (resultCompiled : getLocal context pap.fvarId = .ok (.localGet pap.fvarId, papKind))
    (heapResult : papKind = .object ∨ papKind = .tobject)
    (row : PapOperands context target fixed env captures fields)
    (evaluated : evalArgs env fixed = .ok captures)
    (arityFits : target.params.size < UInt32.size)
    {decl : LCNF.LetDecl .impure} {args : Array (LCNF.Arg .impure)}
    {newCode : List Fir.Wasm.Instruction}
    {params newKinds : Array AbiKind} {callKind : AbiKind} {values : Array Value}
    {names : Option (Array Name)}
    (parameters : declarationParameterKinds? context.program target = some params)
    (fixedRefine : kindsRefine fields (params.extract 0 fields.size) = true)
    (candidates : context.closureCandidates? = names.map fun ns =>
      context.program.decls.filter fun d => ns.contains d.name)
    (allowed : names.elim True (fun ns => ns.contains target.name = true))
    (call : decl.value = .fvar pap.fvarId args)
    (nonempty : args.isEmpty = false)
    (adapted : CodeAdapted context sm sf labels
      (.let pap (rcPrefix pap.fvarId steps (.let decl k))) code)
    (balance : rcBalance 1 steps = some owners)
    (callKindEq : checkedAbiKind decl.type = .ok callKind)
    (callSlot : getLocal context decl.fvarId = .ok (.localGet decl.fvarId, callKind))
    {id : FVarId} {res : AbiKind}
    (caches : context.cachedDeclarations = cachedDeclarationNames context.program)
    (projection : target.value = .code (.return id))
    (effective : effectiveDeclarationResultKind? target = some res)
    (result : res.refines callKind = true)
    (safe : ∀ kind, findLocalKind? (semanticParameterLocalKinds target.params.toList
      params.toList) id = some kind → kind.refines res = true ∨
        (callKind.isObjectLike = true → callKind = .tobject))
    (newCompiled : compileArgs context args = .ok (newCode, newKinds))
    (arguments : evalArgs (bind env pap.fvarId (.object (.heap runtime.nextLocation))) args =
      .ok values)
    (saturated : captures.size + newKinds.size = params.size)
    (newRefine : kindsRefine newKinds
      (params.extract captures.size params.size) = true)
    (refs : ∀ l, Value.object (.heap l) ∈ captures.toList →
      ∃ c, findCell? runtime.heap l = some c ∧ c.live = true)
    (bounds : ∀ loc c, Value.object (.heap loc) ∈ captures.toList →
      findCell? runtime.heap loc = some c → c.live = true →
      c.rc + (captures.toList.countP fun v => match v with
        | .object (.heap l) => l == loc
        | _ => false) < UInt32.size)
    (lengths : (functionBindings sf).length = locals.params.length + locals.locals.length)
    (envRelated : EnvLocalsRelated witness (functionBindings sf) env locals)
    (aligned : ClosureAllocationsAbiAligned context.program witness)
    (dispatch : witness.closureDispatch = sm.closureDispatch)
    (descriptors : witness.closureDescriptors = sm.closureDescriptors)
    (size : sm.imports.size ≤ UInt32.size)
    (state : ExecutionState provider runtime initial witness
      ((ClosureLayout.ofCaptures fields).allocationBytes + reserve)) :
    let middleEnv := bind env pap.fvarId (.object (.heap runtime.nextLocation))
    ∃ (value : Value) (calleeEnv : Env) (rest : Wasm.Program) (final : RuntimeState)
        (next : Wasm.Store Host) (updated : Wasm.Locals) (nextWitness : RefinementWitness),
      let finalEnv := bind middleEnv decl.fvarId value
      bindParams target.params (captures ++ values) = .ok calleeEnv ∧
      lookup calleeEnv id = some value ∧
      (∃ (i : Nat) (param : LCNF.Param .impure), target.params[i]? = some param ∧ param.fvarId = id ∧
        (captures ++ values)[i]? = some value) ∧
      (captures.size < target.params.size ∧ ∃ before, (∀ impl, ExecSteps impl (1 + steps.length)
        { program := context.program, control := .code (.let pap (rcPrefix pap.fvarId steps (.let decl k)))
          env, runtime }
        { program := context.program, control := .code (.let decl k), env := middleEnv,
          runtime := before }) ∧
        takeClosureApplication before runtime.nextLocation =
          .ok (final, target.name, target.params.size, captures)) ∧
      findCell? final.heap runtime.nextLocation =
        some { semanticClosureCell target.name target.params.size captures with
          rc := owners - 1, live := decide (1 < owners) } ∧
      (∀ l cell, findCell? runtime.heap l = some cell → cell.live = true →
        findCell? final.heap l = some (cellAfterTake owners captures l cell)) ∧
      final.nextLocation = runtime.nextLocation + 1 ∧
      ExecutionState provider final next nextWitness reserve ∧
      ClosureAllocationsAbiAligned context.program nextWitness ∧
      nextWitness.closureDispatch = sm.closureDispatch ∧
      nextWitness.closureDescriptors = sm.closureDescriptors ∧
      witness.Extends nextWitness ∧
      HeaderCapacityTransport initial.host.runtime.heap next.host.runtime.heap witness ∧
      FirTalos.Concrete.StateRelated sf final finalEnv next updated nextWitness ∧
      CodeAdapted context sm sf labels k rest ∧
      ∀ (externals : ExternalImpl),
        (ExecSteps externals (steps.length + 5)
          { program := context.program, control := .code (.let pap (rcPrefix pap.fvarId steps (.let decl k)))
            env, runtime }
          { program := context.program, control := .code k, env := finalEnv, runtime := final }) ∧
        ∀ tail Q,
          FirTalos.Concrete.CodeWP context sm sf labels module.wasmModule hosts.env
            final finalEnv k rest next updated nextWitness tail Q →
          FirTalos.Concrete.CodeWP context sm sf labels module.wasmModule hosts.env
            runtime env (.let pap (rcPrefix pap.fvarId steps (.let decl k)))
            code
            initial locals witness tail Q := by
  have arity := declarationParameterKinds?_size_of_some parameters
  have positiveArgs : 0 < newKinds.size := by
    have count {args : List (LCNF.Arg .impure)} {code : List Fir.Wasm.Instruction}
        {ks : List AbiKind} (h : ConstructorArgsCompiled context args code ks) :
        ks.length = args.length := by
      induction h <;> simp_all only [List.length_cons, List.length_nil]
    have length : newKinds.size = args.size := by
      simpa using count (ConstructorArgsCompiled.ofCompileArgs newCompiled)
    rw [length]
    apply Nat.pos_of_ne_zero
    intro zero
    simp [Array.isEmpty, zero] at nonempty
  obtain ⟨before, store, middleLocals, midWitness, callBody, atCall, cursor, same,
      callState, midAbi, grew, firstFrame, lengths', middleRelated, callBodyOk,
      prefixRun, prefixWP⟩ :=
    compiledPap_rc_prefix spec producer targetFound kindEq resultCompiled heapResult row
      evaluated arityFits parameters fixedRefine (by omega) adapted balance lengths envRelated
      aligned dispatch descriptors size state
  obtain ⟨callSource, tailSource, callCode, rest, j', callCompiled, tailCompiled,
      callAdapted, tailAdapted, secondFound, bodyEq⟩ :=
    FirTalos.Concrete.CodeAdapted.let_eq callBodyOk
  obtain ⟨selected, members⟩ := closureSelection_of_lookup candidates targetFound allowed
  obtain ⟨site, _, argsEq, closure, semantic, resultKind, _⟩ :=
    closureSite_of_compile call nonempty callCompiled (lookup_bind_self _ _ _) arguments
      callKindEq callSlot (fun {_} h => members _ h)
  have siteArgs := site.argumentsCompiled
  rw [argsEq, newCompiled] at siteArgs
  have kinds : site.argumentKinds = newKinds :=
    (congrArg Prod.snd (Except.ok.inj siteArgs)).symm
  have fresh : findCell? runtime.heap runtime.nextLocation = none := by
    cases h : findCell? runtime.heap runtime.nextLocation with
    | none => rfl
    | some c => exact (Nat.lt_irrefl _ (state.related.heap.locationsBeforeNext _ c h)).elim
  have absent := rcCapture_notCaptured_of_none refs fresh
  obtain ⟨allocatedRefs, allocatedBounds⟩ :=
    papFresh_captures (fn := target.name) (arity := target.params.size) state.related refs bounds
  obtain ⟨callRefs, callBounds⟩ := rcCapture_transport same absent allocatedRefs allocatedBounds
  have capacity := closureBounds_of_references callState.related callBounds
  have positive : 0 < owners := (rcBalance_accounting Nat.zero_lt_one (by decide) balance).1
  obtain ⟨consumed, taken⟩ :=
    takeClosureApplication_exists atCall rfl rfl (.inl positive) callRefs
  obtain ⟨old, children⟩ := rcCall_cells atCall rfl rfl positive rfl taken absent
  obtain ⟨r, location, captured, fn, sizeEq, targetEq, body⟩ :=
    projection_resolution site atCall rfl (by rw [arity]; rfl) closure targetFound selected
      parameters (by rw [kinds]; exact saturated) (by rw [kinds]; exact newRefine)
      projection effective (by rw [resultKind]; exact result)
  have rowEq : r.parameterKinds = params := by
    have h := r.parametersKnown
    rw [targetEq, parameters] at h
    exact (Option.some.inj h).symm
  have safety : ProjectionSafe r id := by
    intro kind found
    have h := r.targetResult
    rw [targetEq, effective] at h
    rw [targetEq, rowEq] at found
    rw [← Option.some.inj h, resultKind]
    exact (safe kind found).imp_right Or.inl
  have take : takeClosureApplication before r.location =
      .ok (consumed, r.function, r.arity, r.captures) := by
    rw [location, fn, sizeEq, arity, captured]
    exact taken
  have related : ReuseCapacityStateRelated [] sf before
      (bind env pap.fvarId (.object (.heap runtime.nextLocation))) store middleLocals midWitness :=
    ⟨⟨callState.related, callState.clear, middleRelated⟩, by
      intro _ _ h
      simp [findReuseCapacityEvidence?] at h⟩
  have callee := projection_saturated_callee spec r caches body safety
    rejectExternals provider consumed midWitness reserve
  obtain ⟨final, value, next, updated, ri, nextWitness, ⟨sameRuntime, read, kept, post⟩,
      resultFound, _, step⟩ :=
    compiled_saturated_dispatch spec site r callCompiled callAdapted related callState
      midAbi lengths' (by rw [captured]; exact capacity) take callee k
  subst final nextWitness
  cases Option.some.inj (resultFound.symm.trans secondFound)
  have supported : WasmSupported context.program := spec.contextProgram.symm ▸ spec.programSupported
  have position := (projection_position_concat_iff r supported body).mp read
  rw [targetEq, captured, semantic] at position
  have binding := r.parametersBound
  rw [targetEq, captured, semantic] at binding
  refine ⟨value, r.calleeEnv, rest, consumed, next, updated, midWitness, binding, read,
    position, ⟨by omega, before, prefixRun, taken⟩, old, ?_, (closureTake_frame taken).1.trans cursor, post, midAbi,
    grew.closureDispatch.trans dispatch, grew.closureDescriptors.trans descriptors,
    grew, HeaderCapacityTransport.transAcross firstFrame (WitnessTransport.ofExtension grew)
      step.capacityTransport, step.nextRelated.1, ⟨tailSource, tailCompiled, tailAdapted⟩, ?_⟩
  · intro l c found live
    have earlier := state.related.heap.locationsBeforeNext _ _ found
    have prior : findCell? before.heap l = some c := by
      rw [same l (Nat.ne_of_lt earlier)]
      simp [semanticClosureResult, findCell?, Nat.ne_of_gt earlier, found]
    exact children l c (Nat.ne_of_lt earlier) prior live
  intro externals
  constructor
  · rw [show steps.length + 5 = 1 + steps.length + 4 by omega]
    exact appendSourceSteps (prefixRun externals)
      (projection_source_four site r take body read externals k [] [])
  · intro tail Q continued
    apply prefixWP tail Q
    rw [bodyEq]
    exact FirTalos.Concrete.codeWP_callLet callCompiled callAdapted resultFound
      step.ordinary continued

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
