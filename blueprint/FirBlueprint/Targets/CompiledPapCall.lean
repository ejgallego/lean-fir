import FirBlueprint.Targets.CompiledPap
import FirBlueprint.Targets.ClosureSelection
import FirBlueprint.Targets.ClosureCompiledSite
import FirBlueprint.Targets.ClosureLiveCount
import FirBlueprint.Targets.PapExclusiveTake
import FirBlueprint.Targets.PapFreshCaptures

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos FirTalos.Concrete FirTalos.Correctness

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension


/-- A compiled PAP followed by an immediate strict underapplication.
The old closure is consumed exclusively, the new one is allocated at
the next location, and the two Wasm prefixes transport the continuation
through both local writes. Only referenced cells need count headroom. -/
theorem compiledPap_then_underapply
    {program : Fir.LeanIR.ImpureProgram} {context : Fir.Wasm.Context}
    {sourceCode : LCNF.Code .impure} {sm : Fir.Wasm.Module} {sf : Fir.Wasm.Function}
    {module : AdaptedModule} {hosts : FirTalos.Concrete.ResolvedHosts}
    (spec : ConcreteSupportedFunction program context sourceCode sm sf module hosts)
    {labels : LabelContext} {target : LCNF.Decl .impure} {pap : LCNF.LetDecl .impure}
    {env : Env} {fixed : Array (LCNF.Arg .impure)} {captures : Array Value}
    {provider : ConcreteExternalImpl} {runtime : RuntimeState}
    {initial : Wasm.Store Host} {locals : Wasm.Locals} {witness : RefinementWitness}
    {papKind : AbiKind} {fields : Array AbiKind} {reserve : Nat}
    {papSource argCode : List Fir.Wasm.Instruction} {papCode : Wasm.Program}
    (producer : pap.value = .pap target.name fixed)
    (targetFound : context.program.findDecl? target.name = some target)
    (compiled : compileLetValue context pap = .ok papSource)
    (adapted : instructions sm sf labels papSource = .ok papCode)
    (kindEq : checkedAbiKind pap.type = .ok papKind)
    (resultCompiled : getLocal context pap.fvarId = .ok (.localGet pap.fvarId, papKind))
    (heapResult : papKind = .object ∨ papKind = .tobject)
    (regular : ∀ p ∈ target.params.extract 0 fixed.size, ∃ k, checkedAbiKind? p.type = .ok (some k))
    (ordinary : compileArgs context fixed = .ok (argCode, fields))
    (evaluated : evalArgs env fixed = .ok captures)
    (arityFits : target.params.size < UInt32.size)
    {decl : LCNF.LetDecl .impure} {args : Array (LCNF.Arg .impure)}
    {callSource newCode : List Fir.Wasm.Instruction} {callCode : Wasm.Program}
    {params newKinds : Array AbiKind} {callKind : AbiKind} {values : Array Value}
    {names : Option (Array Name)}
    (parameters : declarationParameterKinds? context.program target = some params)
    (fixedRefine : kindsRefine fields (params.extract 0 fields.size) = true)
    (candidates : context.closureCandidates? = names.map fun ns =>
      context.program.decls.filter fun d => ns.contains d.name)
    (allowed : names.elim True (fun ns => ns.contains target.name = true))
    (call : decl.value = .fvar pap.fvarId args)
    (nonempty : args.isEmpty = false)
    (callCompiled : compileLetValue context decl = .ok callSource)
    (callAdapted : instructions sm sf labels callSource = .ok callCode)
    (callKindEq : checkedAbiKind decl.type = .ok callKind)
    (callSlot : getLocal context decl.fvarId = .ok (.localGet decl.fvarId, callKind))
    (heapCall : callKind = .object ∨ callKind = .tobject)
    (newCompiled : compileArgs context args = .ok (newCode, newKinds))
    (arguments : evalArgs (bind env pap.fvarId (.object (.heap runtime.nextLocation))) args =
      .ok values)
    (under : captures.size + newKinds.size < params.size)
    (newRefine : kindsRefine newKinds
      (params.extract captures.size (captures.size + newKinds.size)) = true)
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
      ((ClosureLayout.ofCaptures fields).allocationBytes +
        ((ClosureLayout.ofCaptures (params.extract 0 (captures.size + newKinds.size))).allocationBytes +
          reserve))) :
    let middleEnv := bind env pap.fvarId (.object (.heap runtime.nextLocation))
    let finalEnv := bind middleEnv decl.fvarId (.object (.heap (runtime.nextLocation + 1)))
    ∃ (i j : Nat) (final : RuntimeState) (next : Wasm.Store Host)
        (updated : Wasm.Locals) (nextWitness : RefinementWitness),
      findCell? final.heap runtime.nextLocation =
        some { semanticClosureCell target.name target.params.size captures with rc := 0, live := false } ∧
      findCell? final.heap (runtime.nextLocation + 1) =
        some (semanticClosureCell target.name target.params.size (captures ++ values)) ∧
      final.nextLocation = runtime.nextLocation + 2 ∧
      ExecutionState provider final next nextWitness reserve ∧
      ClosureAllocationsAbiAligned context.program nextWitness ∧
      nextWitness.closureDispatch = sm.closureDispatch ∧
      nextWitness.closureDescriptors = sm.closureDescriptors ∧
      witness.Extends nextWitness ∧
      HeaderCapacityTransport initial.host.runtime.heap next.host.runtime.heap witness ∧
      ∀ (externals : ExternalImpl) (k : LCNF.Code .impure),
        (∃ n, ExecSteps externals n
          { program := context.program, control := .code (.let pap (.let decl k))
            env, runtime }
          { program := context.program, control := .code k, env := finalEnv, runtime := final }) ∧
        ∀ rest tail Q,
          FirTalos.Concrete.CodeWP context sm sf labels module.wasmModule hosts.env
            final finalEnv k rest next updated nextWitness tail Q →
          FirTalos.Concrete.CodeWP context sm sf labels module.wasmModule hosts.env
            runtime env (.let pap (.let decl k))
            (papCode ++ .localSet i :: (callCode ++ .localSet j :: rest))
            initial locals witness tail Q := by
  have compatible : ∀ ks, declarationParameterKinds? context.program target = some ks →
      kindsRefine fields (ks.extract 0 fields.size) = true := by
    intro ks h
    cases Option.some.inj (parameters.symm.trans h)
    exact fixedRefine
  obtain ⟨i, mid, middleLocals, midWitness, firstSlot, lengths', midState, midAbi,
      grew, middleRelated, firstFrame, firstStep⟩ :=
    compiledPap_dispatch spec producer targetFound compiled adapted kindEq resultCompiled
      heapResult regular ordinary evaluated arityFits compatible lengths envRelated aligned
      dispatch descriptors size state
  obtain ⟨selected, members⟩ := closureSelection_of_lookup candidates targetFound allowed
  obtain ⟨site, _, argsEq, closure, semantic, resultKind, _⟩ :=
    closureSite_of_compile call nonempty callCompiled (lookup_bind_self _ _ _) arguments
      callKindEq callSlot (fun {_} h => members _ h)
  have siteArgs := site.argumentsCompiled
  rw [argsEq, newCompiled] at siteArgs
  have kinds : site.argumentKinds = newKinds :=
    (congrArg Prod.snd (Except.ok.inj siteArgs)).symm
  have arity := declarationParameterKinds?_size_of_some parameters
  have liveCell : findCell?
      (semanticClosureResult runtime target.name target.params.size captures).heap
      runtime.nextLocation = some (semanticClosureCell target.name target.params.size captures) := by
    simp [semanticClosureResult, findCell?]
  obtain ⟨midRefs, midBounds⟩ :=
    papFresh_captures (fn := target.name) (arity := target.params.size) state.related refs bounds
  have capacity := closureBounds_of_references midState.related midBounds
  obtain ⟨j, secondSlot, _, valid, _⟩ :=
    papResult_slot (decl := decl) (locals := middleLocals) spec callSlot lengths'
  have operationCount := (runtimeOperations_le_imports
    (LazyCacheGeneratedEnvironment.lower_of_lowerSupported spec.lowered)).trans size
  have midCallState : ExecutionState provider
      (semanticClosureResult runtime target.name target.params.size captures) mid midWitness
      ((ClosureLayout.ofCaptures
        (params.extract 0 (captures.size + site.argumentKinds.size))).allocationBytes + reserve) :=
    by rw [kinds]; exact midState
  obtain ⟨consumed, next, updated, nextWitness, taken, cursor, table, desc, post,
      abi, growth, lastFrame, secondStep⟩ :=
    generatedUnderapplication_dispatch spec site callCompiled callAdapted selected parameters
      (by rw [kinds]; exact under) (by rw [resultKind]; exact heapCall)
      (by rw [kinds]; exact newRefine) closure secondSlot valid middleRelated
      liveCell rfl (by rw [arity]; rfl) (.inl Nat.zero_lt_one)
      midRefs capacity midAbi (grew.closureDispatch.trans dispatch)
      (grew.closureDescriptors.trans descriptors) operationCount midCallState
  obtain ⟨exclusive, dead, _, _⟩ :=
    papExclusive_take runtime target.name target.params.size captures
  rw [arity, exclusive] at taken
  have consumedEq := congrArg Prod.fst (Except.ok.inj taken)
  dsimp only at consumedEq
  have old : findCell? consumed.heap runtime.nextLocation =
      some { semanticClosureCell target.name target.params.size captures with rc := 0, live := false } := by
    rw [← consumedEq]
    exact dead
  have atNext : consumed.nextLocation = runtime.nextLocation + 1 := cursor
  rw [semantic, arity] at post
  rw [semantic, arity, atNext] at secondStep
  refine ⟨i, j, _, next, updated, nextWitness, ?_, ?_, ?_, post, abi,
    table, desc, grew.trans growth, HeaderCapacityTransport.transAcross firstFrame
      (WitnessTransport.ofExtension grew) lastFrame, ?_⟩
  · simp [semanticClosureResult, findCell?, atNext, old]
  · simp [semanticClosureResult, findCell?, atNext]
  · exact congrArg Nat.succ atNext
  intro externals k
  have first := firstStep externals (.let decl k)
  have second := secondStep externals k
  constructor
  · obtain ⟨_, prefixSteps⟩ := first.1
    obtain ⟨_, suffixSteps⟩ := second.1
    exact ExecSteps.trans prefixSteps suffixSteps
  · intro rest tail Q continued
    exact FirTalos.Concrete.codeWP_callLet compiled adapted firstSlot first
      (FirTalos.Concrete.codeWP_callLet callCompiled callAdapted secondSlot second continued)


end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
