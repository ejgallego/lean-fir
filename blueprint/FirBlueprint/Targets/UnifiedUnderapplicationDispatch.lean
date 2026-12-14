import FirBlueprint.Targets.ClosureArityBound
import FirBlueprint.Targets.ClosurePrefixAlignment
import FirBlueprint.Targets.UnifiedClosureConsumption
import FirBlueprint.Targets.UnifiedUnderapplicationArguments
import FirBlueprint.Targets.UnifiedUnderapplicationMatch
import FirTalos.ConcreteReuseCapacityCallCorrectness

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos FirTalos.Concrete FirTalos.Correctness

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

private theorem adaptedCallSet
    {sm : Fir.Wasm.Module} {sf : Fir.Wasm.Function} {labels : LabelContext}
    {argCode : List Fir.Wasm.Instruction} {op : RuntimeOp} {result : FVarId}
    {body : Wasm.Program} {index : Nat}
    (adapted : instructions sm sf labels
      (argCode ++ [.call (.runtime op), .localSet result]) = .ok body)
    (found : findFVar? (functionBindings sf) result = some index) :
    ∃ code id, instructions sm sf labels argCode = .ok code ∧
      callIndex? sm (.runtime op) = some id ∧
      body = code ++ [.call id, .localSet index] := by
  obtain ⟨code, tail, compiled, rest, rfl⟩ := instructions_append_eq_ok adapted
  change findFVar? (sf.params.toList ++ sf.locals.toList) result = some index at found
  cases h : callIndex? sm (.runtime op) with
  | none => simp [instructions, instruction, h, Bind.bind, Except.bind] at rest
  | some id =>
    refine ⟨code, id, compiled, rfl, ?_⟩
    simp [instructions, instruction, h, found, Bind.bind, Except.bind, pure, Except.pure] at rest
    rw [← rest]

private theorem partialApplicationContract
    {program : Fir.LeanIR.ImpureProgram} {context : Fir.Wasm.Context}
    {sourceCode : LCNF.Code .impure} {sm : Fir.Wasm.Module} {sf : Fir.Wasm.Function}
    {target : AdaptedModule} {hosts : FirTalos.Concrete.ResolvedHosts}
    (spec : ConcreteSupportedFunction program context sourceCode sm sf target hosts)
    {fn : Name} {arity fixed id : Nat} {fields : Array AbiKind} {kind : AbiKind}
    (found : callIndex? sm (.runtime (.partialApply fn arity fixed fields kind)) = some id) :
    ∃ imp, target.wasmModule.imports[id]? = some imp ∧
      id < target.wasmModule.imports.length ∧
      hosts.spec.contracts[id]? = some (partialApplyContract fn arity fixed fields kind) ∧
      imp.params.length = fields.size ∧ imp.results.length = 1 := by
  obtain ⟨imp, imported, bound, contracted, params, results⟩ := spec.runtimeCallsAligned found
  obtain ⟨_, contract, _, contractFound, _⟩ := spec.hostsSatisfy id bound
  have someContract := contracted.symm.trans contractFound
  refine ⟨imp, imported, bound, ?_, params, results⟩
  simp only [resolvedContract?, hostFn?] at someContract contracted
  split at someContract
  · rename_i represented
    change hosts.spec.contracts[id]? = some (fun initial args result =>
      result = partialApplyStep fn arity fixed fields kind initial args)
    simpa only [represented, ite_true, Option.map_some, partialApplyFn]
      using contracted
  · simp at someContract

private theorem partialApplicationLength
    {fn : Name} {arity fixed : Nat} {fields : Array AbiKind} {kind : AbiKind}
    {initial next : Wasm.Store Host} {args results : List Wasm.Value}
    (invoked : partialApplyStep fn arity fixed fields kind initial args = .Return results next) :
    args.length = fixed := by
  by_contra h
  simp [partialApplyStep, h, trap] at invoked

/-- A strict underapplication stages the call, allocates the combined
closure, then pops the pending bind frame. -/
theorem underapplicationSource_three
    {context : Fir.Wasm.Context} {decl : LCNF.LetDecl .impure} {sourceEnv : Env}
    (site : SaturatedClosureCallSite context decl sourceEnv)
    {target : LCNF.Decl .impure} {parameterKinds : Array AbiKind}
    {location : Location} {runtime consumed : RuntimeState} {captures : Array Value}
    (sourceClosure : site.sourceClosure = .object (.heap location))
    (targetFound : context.program.findDecl? target.name = some target)
    (parameters : declarationParameterKinds? context.program target = some parameterKinds)
    (under : captures.size + site.argumentKinds.size < parameterKinds.size)
    (take : Fir.LeanIR.Impure.takeClosureApplication runtime location =
      .ok (consumed, target.name, parameterKinds.size, captures))
    (externals : ExternalImpl) (continuation : LCNF.Code .impure) :
    ExecSteps externals 3
      { program := context.program, control := .code (.let decl continuation)
        env := sourceEnv, runtime }
      { program := context.program, control := .code continuation
        env := bind sourceEnv decl.fvarId (.object (.heap consumed.nextLocation))
        runtime := semanticClosureResult consumed target.name parameterKinds.size
          (captures ++ site.semanticArgs) } := by
  have arity := declarationParameterKinds?_size_of_some parameters
  have fewer : (captures ++ site.semanticArgs).size < target.params.size := by
    rw [Array.size_append, site.semanticArgs_size, ← site.argumentKinds_size, ← arity]
    exact under
  have nonempty : site.semanticArgs.isEmpty = false := by
    simpa [Array.isEmpty, site.semanticArgs_size] using site.nonempty
  have staged :
      executeStep externals {
          program := context.program, control := .code (.let decl continuation)
          env := sourceEnv, runtime := runtime } =
        .next {
          program := context.program, control := .invokeValue site.sourceClosure site.semanticArgs
          env := sourceEnv, frames := [.bind decl.fvarId continuation sourceEnv []]
          runtime := runtime } := by
    simp [executeStep, coreStep, evalLetValue, lookupValue, site.valueEq, site.sourceLookup,
      site.argumentsEvaluated, nonempty, pushBindFrame, Bind.bind, Except.bind, pure, Except.pure]
  have allocated :
      executeStep externals {
          program := context.program, control := .invokeValue site.sourceClosure site.semanticArgs
          env := sourceEnv, frames := [.bind decl.fvarId continuation sourceEnv []]
          runtime := runtime } =
        .next {
          program := context.program, control := .yielded (.object (.heap consumed.nextLocation))
          env := sourceEnv, frames := [.bind decl.fvarId continuation sourceEnv []]
          runtime := semanticClosureResult consumed target.name parameterKinds.size
            (captures ++ site.semanticArgs) } := by
    simp only [executeStep, coreStep, invokeClosure, sourceClosure, take, invokeDecl, targetFound,
      fewer, ite_true, alloc_closure_eq, arity]
    rfl
  exact .step staged (.step allocated (.step (by simp [executeStep, coreStep]) (.refl _)))

private theorem checkedIndex_lookup {α : Type} [BEq α] [LawfulBEq α]
    {table : Array α} {item : α} {index : Nat} {id : UInt32} {field : String}
    (found : table.findIdx? (· == item) = some index)
    (encoded : uint32Field field index = .ok id) : table[id.toNat]? = some item := by
  obtain ⟨bound, eq, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp found
  obtain ⟨fits, rfl⟩ := uint32Field_success _ _ _ encoded
  rw [UInt32.toNat_ofNat_of_lt' fits, Array.getElem?_eq_getElem bound, eq_of_beq eq]

private theorem targetLookupOfId {table : ClosureDispatchTable} {fn : Name} {id : UInt32}
    (resolved : closureTargetId table fn = .ok id) :
    table.lookup? id = some fn := by
  unfold closureTargetId at resolved
  cases h : table.resolve? fn with
  | none => simp [h, throw, throwThe, MonadExceptOf.throw] at resolved
  | some index =>
    rw [h] at resolved
    exact checkedIndex_lookup (index := index) (field := "closure target id") h resolved

private theorem descriptorLookupOfId {table : ClosureDescriptorTable}
    {fields : Array AbiKind} {id : UInt32}
    (resolved : closureDescriptorId table fields = .ok id) :
    table.lookup? id = some fields := by
  let : LawfulBEq AbiKind := {
    eq_of_beq := by
      intro a b h
      cases a <;> cases b <;> first | rfl | contradiction
    rfl := by intro a; cases a <;> rfl }
  unfold closureDescriptorId at resolved
  cases h : table.resolve? fields with
  | none => simp [h, throw, throwThe, MonadExceptOf.throw] at resolved
  | some index =>
    rw [h] at resolved
    exact checkedIndex_lookup (index := index) (field := "closure capture descriptor id") h resolved

open private declaration_eq_of_programNamesUnique
  from FirTalos.ConcreteReuseCapacityCacheCorrectness

/-- Execute a compiled underapplication through the enclosing let store.
Recover the executable cases from the ordinary lowering and adaptation
equations. The call site records local compilation and evaluation facts
shared with saturation. Here the arguments leave parameters unfilled. -/
theorem compiledUnderapplication_dispatch
    {program : Fir.LeanIR.ImpureProgram} {context : Fir.Wasm.Context}
    {sourceCode : LCNF.Code .impure} {sm : Fir.Wasm.Module} {sf : Fir.Wasm.Function}
    {module : AdaptedModule} {hosts : FirTalos.Concrete.ResolvedHosts}
    (spec : ConcreteSupportedFunction program context sourceCode sm sf module hosts)
    {labels : LabelContext} {target : LCNF.Decl .impure}
    {decl : LCNF.LetDecl .impure} {sourceEnv : Env}
    (site : SaturatedClosureCallSite context decl sourceEnv)
    {parameterKinds : Array AbiKind} {resultIndex : Nat}
    {source : List Fir.Wasm.Instruction} {code : Wasm.Program}
    (compiled : compileLetValue context decl = .ok source)
    (adaptedCode : instructions sm sf labels source = .ok code)
    {provider : ConcreteExternalImpl} {runtime consumed : RuntimeState}
    {initial : Wasm.Store Host} {locals : Wasm.Locals} {witness : RefinementWitness}
    {location : Location} {cell : HeapCell}
    {captures : Array Value} {targetId descriptorId : UInt32} {reserve : Nat}
    (selectedTarget : target ∈ (context.closureCandidates?.getD context.program.decls).toList)
    (parameters : declarationParameterKinds? context.program target = some parameterKinds)
    (under : captures.size + site.argumentKinds.size < parameterKinds.size)
    (heapResult : site.resultKind = .object ∨ site.resultKind = .tobject)
    (argumentsRefine : kindsRefine site.argumentKinds
      (parameterKinds.extract captures.size (captures.size + site.argumentKinds.size)) = true)
    (sourceClosure : site.sourceClosure = .object (.heap location))
    (resultFound : findFVar? (functionBindings sf) decl.fvarId = some resultIndex)
    (resultValid : resultIndex < locals.params.length + locals.locals.length)
    (envRelated : EnvLocalsRelated witness (functionBindings sf) sourceEnv locals)
    (found : findCell? runtime.heap location = some cell)
    (live : cell.live = true)
    (objectEq : cell.object = .closure target.name parameterKinds.size captures)
    (sharedCapacity : ∀ parent,
      setCell runtime location { cell with rc := cell.rc - 1 } = .ok parent →
        ClosureRetainCapacity parent captures.toList)
    (take : Fir.LeanIR.Impure.takeClosureApplication runtime location =
      .ok (consumed, target.name, parameterKinds.size, captures))
    (aligned : ClosureAllocationsAbiAligned context.program witness)
    (targetIdEq : closureTargetId witness.closureDispatch target.name = .ok targetId)
    (descriptorIdEq : closureDescriptorId witness.closureDescriptors
      (parameterKinds.extract 0 (captures.size + site.argumentKinds.size)) = .ok descriptorId)
    (state : ExecutionState provider runtime initial witness
      ((ClosureLayout.ofCaptures
        (parameterKinds.extract 0 (captures.size + site.argumentKinds.size))).allocationBytes +
        reserve)) :
    ∃ (next : Wasm.Store Host) (updated : Wasm.Locals)
        (nextWitness : RefinementWitness),
      ExecutionState provider
        (semanticClosureResult consumed target.name parameterKinds.size (captures ++ site.semanticArgs))
        next nextWitness reserve ∧
      ClosureAllocationsAbiAligned context.program nextWitness ∧
      witness.Extends nextWitness ∧
      HeaderCapacityTransport initial.host.runtime.heap next.host.runtime.heap witness ∧
      ∀ (externals : ExternalImpl) (continuation : LCNF.Code .impure),
        FirTalos.Concrete.CallLetStepSimulates context sf module.wasmModule hosts.env
          externals decl continuation code runtime
          (semanticClosureResult consumed target.name parameterKinds.size (captures ++ site.semanticArgs))
          sourceEnv (.object (.heap consumed.nextLocation)) initial next locals updated
          resultIndex witness nextWitness := by
  -- Identify the exact dispatch emitted by the let compiler.
  have expected : compileLetValue context decl =
      .ok (compileClosureDispatch context decl.fvarId site.closureId
        site.resultKind site.argumentCode site.argumentKinds) := by
    simp [compileLetValue, letValueKind, site.valueEq, site.kindEq, site.closureCompiled,
      site.argumentsCompiled, site.nonempty, Bind.bind, Except.bind, pure, Except.pure]
  rw [expected] at compiled
  cases Except.ok.inj compiled
  obtain ⟨closureIndex, closureFound, closureKindAt⟩ := spec.localsAligned site.closureCompiled
  obtain ⟨_, resultFound', resultKindAt⟩ := spec.localsAligned site.resultCompiled
  rw [resultFound] at resultFound'
  cases Option.some.inj resultFound'
  have closureLookup := site.sourceLookup.trans (congrArg some sourceClosure)
  have related : FirTalos.Concrete.StateRelated sf runtime sourceEnv initial locals witness :=
    ⟨state.related, state.clear, envRelated⟩
  obtain ⟨physical, closureLocal, valueRel⟩ :=
    related.resolve closureLookup closureFound closureKindAt
  obtain ⟨address, rfl, mapped⟩ := valueRel.heapAddress
  -- Recover every matcher from the adapted chain, then locate the first hit.
  have arityFits := closureArity_fits state.related mapped found live objectEq
  obtain ⟨rows, rowsEq⟩ := spec.saturatedClosureCandidateAdapterResolver site adaptedCode
  obtain ⟨candidates, executed⟩ :=
    ClosureCandidateAdapterCase.executeAll_of_refines (closureIndex := closureIndex) rows
      state.related state.tables.dispatch state.tables.descriptors.symm mapped found live objectEq
      sharedCapacity take
  have generated := rowsEq.trans executed
  have unique : context.program.NamesUnique := spec.contextProgram.symm ▸ spec.programNamesUnique
  obtain ⟨before, selected, suffix, rfl, misses, hit, body⟩ :=
    firstUnderapplicationMatch unique (fun _ h => site.selectedTargetsFromProgram h)
      selectedTarget parameters site.argumentKinds_nonempty under
      (kindsLeanCompatible_of_kindsRefine argumentsRefine) heapResult candidates generated
      state.related state.tables.dispatch state.tables.descriptors.symm mapped found live objectEq
  -- The recorded successor is the post-consumption store, even for shared closures.
  obtain ⟨middle, application, kinds, matched, snapshot, appRel, _, firstTransport, middleState⟩ :=
    closureMatch_preservesExecutionState state mapped found live objectEq sharedCapacity take
  have matchEq := selected.sourceMatcher.symm.trans (congrArg Prod.fst body)
  simp only [List.cons.injEq, Instruction.call.injEq, CallTarget.runtime.injEq,
    RuntimeOp.closureMatches.injEq, and_true, true_and] at matchEq
  obtain ⟨fnEq, arityEq, fixedEq⟩ := matchEq
  have op := selected.operation
  rw [fnEq, arityEq, fixedEq, hit] at op
  have middleEq : selected.nextStore = middle := by
    exact (Wasm.HostResult.Return.inj (op.symm.trans matched)).2
  subst middle
  have adapted := selected.bodyAdapted
  rw [body] at adapted
  obtain ⟨argCode, id, assembledCode, callFound, targetBody⟩ :=
    adaptedCallSet adapted resultFound
  -- Recover the old capture ABI from the allocation descriptor in the snapshot.
  obtain ⟨actual, row, targetFound, rowEq, _, refines⟩ := aligned.ofApplication appRel
  have member : actual ∈ context.program.decls := Array.mem_of_find?_eq_some
    (p := fun d : LCNF.Decl .impure => d.name == target.name) targetFound
  have sameName : (actual.name == target.name) = true :=
    Array.find?_some (xs := context.program.decls) (a := actual)
      (p := fun d : LCNF.Decl .impure => d.name == target.name) targetFound
  have actualEq : actual = target :=
    declaration_eq_of_programNamesUnique unique
      (by simpa using member)
      (site.selectedTargetsFromProgram selectedTarget)
      (eq_of_beq sameName)
  subst actual
  rw [parameters] at rowEq
  cases Option.some.inj rowEq
  rw [middleState.tables.dispatch] at targetIdEq
  rw [← middleState.tables.descriptors] at descriptorIdEq
  obtain ⟨physicalArgs, next, word, nextWitness, assembly, invoked, post, resultRel,
      extension, lastTransport, binding⟩ :=
    compiledUnderapplication_preservesExecutionState spec closureFound closureLocal
      assembledCode snapshot appRel refines site.argumentsCompiled site.argumentsEvaluated envRelated
      argumentsRefine under arityFits heapResult targetIdEq (targetLookupOfId targetIdEq)
      descriptorIdEq (descriptorLookupOfId descriptorIdEq) middleState
  obtain ⟨updated, resultSet⟩ := locals_set?_exists
    (value := .i32 (UInt32.ofNat word.value)) resultValid
  have bound := related.bindAfter extension post.related post.clear resultFound resultKindAt
    resultRel resultSet
  have chain := instructions_compileClosureDispatch _ generated closureFound resultFound
  rw [adaptedCode] at chain
  cases Except.ok.inj chain
  have nextAligned : ClosureAllocationsAbiAligned context.program nextWitness := by
    rw [binding]
    exact closurePrefix_bind_aligned aligned targetFound parameters under
  refine ⟨next, updated, nextWitness, post, nextAligned, extension,
    MappedHeaderCapacityTransport.trans firstTransport lastTransport, ?_⟩
  intro externals continuation
  refine ⟨⟨3, underapplicationSource_three site sourceClosure targetFound parameters under take
    externals continuation⟩, related, bound, ?_⟩
  -- Run the host import and carry the local write through the enclosing branches.
  obtain ⟨imp, imported, inBounds, contract, params, results⟩ :=
    partialApplicationContract spec callFound
  have count : imp.params.length = physicalArgs.length := by
    rw [params, partialApplicationLength (kind := site.resultKind) invoked, Array.size_extract]
    omega
  intro rest Q tail continued
  have selectedWP :
      Wasm.wp module.wasmModule selected.targetBody
        (closureDispatchSelectedPost module.wasmModule hosts.env tail before.length
          (.localGet resultIndex :: .localSet resultIndex :: rest) Q)
        selected.nextStore { locals with values := tail } hosts.env := by
    rw [targetBody]
    apply wp_partialApplyBody_of_assembly assembly imported spec.hostsSatisfy inBounds
      contract count results invoked resultSet
    apply Wasm.wp_nil.mpr
    apply closureDispatchSelectedPost_fallthrough before.length
    exact wp_closureDispatchResult resultSet continued
  simpa only [List.append_assoc, List.cons_append, List.nil_append] using
    wp_compileClosureDispatch_of_selected before selected suffix (.localSet resultIndex :: rest)
      Q closureLocal spec.hostsSatisfy related.clearFailure misses (by simp [hit]) selectedWP

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
